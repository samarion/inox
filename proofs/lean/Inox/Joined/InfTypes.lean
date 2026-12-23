/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.DefCodes
import Inox.Joined.DfltPer
import Inox.Joined.DiffCheck
import Inox.Joined.FoEq

/-!
# Types of functions with infinitely many function values

A type of functions has infinitely many classes of function values in two cases: its results are of
infinitely many classes, as the function that always gives a value (`constV`) is of another class for
each of them; or one of its parameters is of a first-order type with infinitely many values, and
there are two classes of results, as the function that tells one value from the others (`testF`) is
of another class for each value.

A first-order type has infinitely many values where a part of its values has, or where it is a
datatype whose values hold values of the same datatype (`nestTy`), such as the lists of a finite type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- The function of parameters of the types `Ts`, `A` and `Us` that gives `a` where the parameter of the
type `A` is `v`, and `b` elsewhere. -/
def testF (Ts : List Ty) (A : Ty) (Us : List Ty) (v a b : Value) : Value :=
  .ClosureV (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))
    (.IfExpr (.Equals (.Variable "$y") (.Variable "v")) (.Variable "a") (.Variable "b"))
    (.Env [] [.Binding "v" v, .Binding "a" a, .Binding "b" b])

theorem param_ids_dflt (Ts : List Ty) : param_ids (Ts.map (.Param "$x")) = Ts.map fun _ => "$x" := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, param_ids, ih]

theorem param_ids_app (a b : List Param) : param_ids (a ++ b) = param_ids a ++ param_ids b := by
  induction a with
  | nil => rfl
  | cons p a ih => cases p; simp only [List.cons_append, param_ids, ih]

theorem param_types_app (a b : List Param) : param_types (a ++ b) = param_types a ++ param_types b := by
  induction a with
  | nil => rfl
  | cons p a ih => cases p; simp only [List.cons_append, param_types, ih]

/-- A variable that none of the parameters names has the type that the rest of the context gives. -/
theorem ibVarTy_skip {x : Id} : ∀ {ids : List Id} {Ts : List Ty} {Γ : List (Id × Ty)}, x ∉ ids →
    ibVarTy (ids.zip Ts ++ Γ) x = ibVarTy Γ x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ids, T :: Ts, Γ, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.cons_append, ibVarTy, ite_eq_right h.1, ibVarTy_skip h.2]

/-- A variable that none of the parameters names has the value that the environment gives. -/
theorem lookup_skip {x : Id} : ∀ {ids : List Id} {vs : List Value} {bs l : List Binding},
    bind_all ids vs = .Ok bs → x ∉ ids → lookup_var (append_env bs l) x = lookup_var l x
  | [], [], bs, l, h, _ => by simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
  | y :: ids, v :: vs, bs, l, h, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bind_all] at h
    split at h <;> cases h
    next bs' hb => simp only [append_env, lookup_var, dite_eq_right hx.1, lookup_skip hb hx.2]
  | [], _ :: _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, h, _ => by simp [bind_all] at h

/-- A parameter has its argument, where none before it has its name. -/
theorem lookup_at {x : Id} {w : Value} {is : List Id} {ys : List Value} : ∀ {ids : List Id} {xs : List Value}
    {bs l : List Binding}, bind_all (ids ++ x :: is) (xs ++ w :: ys) = .Ok bs → ids.length = xs.length →
    x ∉ ids → lookup_var (append_env bs l) x = .Ok w
  | [], [], bs, l, h, _, _ => by
    simp only [List.nil_append, bind_all] at h
    split at h <;> cases h
    simp [append_env, lookup_var]
  | y :: ids, v :: xs, bs, l, h, hl, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [List.cons_append, bind_all] at h
    split at h <;> cases h
    next bs' hb =>
      simp only [append_env, lookup_var, dite_eq_right hx.1,
        lookup_at hb (by simpa using hl) hx.2]
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h

theorem not_mem_dflt {x : Id} (h : x ≠ "$x") (Ts : List Ty) : x ∉ Ts.map fun _ => "$x" := by
  simp [h]

/-- The applications of the function that always gives a value. -/
theorem constV_apply {Ts : List Ty} {v : Value} {xs : List Value} (hl : Ts.length = xs.length) :
    apply O P true 2 (constV Ts v) xs = .Ok v := by
  have hl : (param_ids (constParams Ts)).length = xs.length := by
    simp only [constParams, param_ids_dflt, List.length_map, hl]
  obtain ⟨bs, hb⟩ := Inox.Lowered.bind_all_ok' hl
  rw [constV, apply]
  simp only [hb]
  have := lookup_skip (l := [.Binding constVar v]) (x := constVar) hb (by
    simp only [constParams, param_ids_dflt]; exact not_mem_dflt (by decide) Ts)
  simp [eval, env_vars, this, lookup_var]

section
variable {Ts Us : List Ty} {A U : Ty} {v a b : Value}

theorem param_types_test : param_types (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x")) =
    Ts ++ A :: Us := by
  simp only [param_types_app, param_types, param_types_dflt]

theorem param_ids_test : param_ids (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x")) =
    (Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x" := by
  simp only [param_ids_app, param_ids, param_ids_dflt]

theorem not_mem_test {x : Id} (h : x ≠ "$x") (h' : x ≠ "$y") :
    x ∉ (Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x" := by simp [h, h']

/-- The function that tells a value from the others of its type is one of type-checked closures, where
equality compares the values of the type. -/
theorem testF_tcv (hT : erase_all (Ts ++ A :: Us) = Ts ++ A :: Us) (hU : erase U = U)
    (hA : compTy (compSorts (pCs P) (pSs P)) A = true)
    (hv : TCV O P A v) (ha : TCV O P U a) (hb : TCV O P U b) :
    TCV O P (.FunctionType (Ts ++ A :: Us) U) (testF Ts A Us v a b) := by
  have hE : erase A = A := forall_of_erase_all hT A (by simp)
  let Γ : List (Id × Ty) := [("v", A), ("a", U), ("b", U)]
  have hg : ∀ x, x ≠ "$x" → x ≠ "$y" → ibVarTy (((Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x").zip
      (Ts ++ A :: Us) ++ Γ) x = ibVarTy Γ x := fun x h h' => ibVarTy_skip (not_mem_test h h')
  have hy : ibVarTy (((Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x").zip
      (Ts ++ A :: Us) ++ Γ) "$y" = some A := by
    rw [List.zip_append (by simp), List.append_assoc, ibVarTy_skip (not_mem_dflt (by decide) Ts)]
    simp [ibVarTy]
  have hbd : tcE (pCs P) (pSs P) [] [] ((param_ids (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))).zip
      (erase_all ((param_types (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))).map
        (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ Γ)
      (.IfExpr (.Equals (.Variable "$y") (.Variable "v")) (.Variable "a") (.Variable "b")) = some U := by
    rw [param_types_test, param_ids_test, esubsts_nil, hT]
    simp only [tcE, hy, hg "v" (by decide) (by decide), hg "a" (by decide) (by decide),
      hg "b" (by decide) (by decide)]
    simp [Γ, ibVarTy, hE, hU, hA, (ebeq_iff_l hE).2 rfl, (ebeq_iff_l hU).2 rfl, isTy, isError, ebeq]
  have := TCV.clo (O := O) (P := P) (tys := []) (vs := [.Binding "v" v, .Binding "a" a, .Binding "b" b])
    [] gtOk_nil [] Γ hbd
    (fun x _ => by
      by_cases h1 : x = "v" <;> by_cases h2 : x = "a" <;> by_cases h3 : x = "b" <;>
        simp [Γ, ibVarTy, lookup_var, h1, h2, h3])
    (fun x T c hx hc => by
      simp only [Γ, ibVarTy, lookup_var] at hx hc
      split at hx
      · next h => simp only [h, dite_true, Result.Ok.injEq, Option.some.injEq] at hx hc; subst hx hc; rwa [hE]
      · next h1 =>
        simp only [h1, dite_false] at hc
        split at hx
        · next h => simp only [h, dite_true, Result.Ok.injEq, Option.some.injEq] at hx hc; subst hx hc; rwa [hU]
        · next h2 =>
          simp only [h2, dite_false] at hc
          split at hx
          · next h => simp only [h, dite_true, Result.Ok.injEq, Option.some.injEq] at hx hc; subst hx hc; rwa [hU]
          · cases hx) tyAgree_nil
  rw [param_types_test, esubsts_nil, hT, hU] at this
  exact this

/-- Its applications tell the value from the others, by their normal forms. -/
theorem testF_apply (hO : O.SoundRest) (hA : FoTy P A) (hv : TCV O P A v) {xs ys : List Value} {w : Value}
    (hw : TCV O P A w) (h1 : Ts.length = xs.length) (h2 : Us.length = ys.length) :
    ∃ n, (canonD w = canonD v → apply O P true n (testF Ts A Us v a b) (xs ++ w :: ys) = .Ok a) ∧
      (canonD w ≠ canonD v → apply O P true n (testF Ts A Us v a b) (xs ++ w :: ys) = .Ok b) := by
  obtain ⟨bs, hb⟩ := Inox.Lowered.bind_all_ok' (vs := xs ++ w :: ys)
    (show (param_ids (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))).length = _ by
      simp [param_ids_test, h1, h2])
  have hb' := hb
  rw [param_ids_test] at hb
  have hg := fun x h h' l => lookup_skip (l := l) (x := x) hb (not_mem_test h h')
  have hy := fun l => lookup_at (l := l) hb (by simp [h1]) (not_mem_dflt (by decide) Ts)
  have he := fun n => value_eq_canonD (n := n) hO hA (tcv_valTy hw) (tcv_valTy hv)
  refine ⟨5, fun h => ?_, fun h => ?_⟩ <;> rw [testF, apply] <;> simp only [hb'] <;>
    simp [eval, env_vars, eval_bool, hy, hg, lookup_var, he, h]

end

/-! ## Infinitely many classes -/

variable [ByResults]

/-- Where the results of a type of functions are of infinitely many classes, so are the function
values, unless a parameter has no value. -/
theorem InfT.const (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty} {xs : List Value}
    (hs : ∀ v, SelfT O P U v → SelfT O P (.FunctionType Ts U) (constV Ts v))
    (hx : SelfTs O P Ts xs) (hl : Ts.length = xs.length) (h : InfT O P U) :
    InfT O P (.FunctionType Ts U) := by
  obtain ⟨g, hg, hi⟩ := h
  refine ⟨fun n => constV Ts (g n), fun n => hs _ (hg n), fun m n h => hi m n ?_⟩
  obtain ⟨k, b, hb, hab⟩ := (csame_apply_fun hO hTW hx h).1 _ _ (constV_apply hl)
  rwa [apply_ok_unique hO hb (constV_apply hl)] at hab

/-- Where a parameter of a type of functions is of a first-order type with infinitely many values, and
there are results of two classes, there are function values of infinitely many classes, unless
another parameter has no value. -/
theorem InfT.test (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts Us : List Ty} {A U : Ty}
    {xs ys : List Value} {a b : Value} (hA : FoTy P A) (h1 : Ts.length = xs.length)
    (h2 : Us.length = ys.length)
    (hs : ∀ v, SelfT O P A v → SelfT O P (.FunctionType (Ts ++ A :: Us) U) (testF Ts A Us v a b))
    (hx : ∀ v, SelfT O P A v → SelfTs O P (Ts ++ A :: Us) (xs ++ v :: ys))
    (hab : ¬ CSame O P U a b) {g : Nat → Value} (hg : ∀ n, SelfT O P A (g n))
    (hi : ∀ m n, canonD (g m) = canonD (g n) → m = n) :
    InfT O P (.FunctionType (Ts ++ A :: Us) U) := by
  refine ⟨fun n => testF Ts A Us (g n) a b, fun n => hs _ (hg n), fun m n h => ?_⟩
  by_contra hne
  obtain ⟨k, hk, -⟩ := testF_apply (Ts := Ts) (Us := Us) (a := a) (b := b) hO.toSoundRest hA (hg m).tcv (hg m).tcv h1 h2
  obtain ⟨l, -, hl⟩ := testF_apply (Ts := Ts) (Us := Us) (a := a) (b := b) hO.toSoundRest hA (hg n).tcv (hg m).tcv h1 h2
  obtain ⟨j, c, hc, hac⟩ := (csame_apply_fun hO hTW (hx _ (hg m)) h).1 _ _ (hk rfl)
  rw [apply_ok_unique hO hc (hl fun h => hne (hi m n h))] at hac
  exact hab hac

/-- First-order values of infinitely many normal forms are of infinitely many classes. -/
theorem InfT.fo {T : Ty} (hT : FoTy P T) {g : Nat → Value} (hg : ∀ n, SelfT O P T (g n))
    (hi : ∀ m n, canonD (g m) = canonD (g n) → m = n) : InfT O P T :=
  ⟨g, hg, fun m n h => hi m n (csame_fo hT h)⟩

theorem relTs_of_selfT {Ts : List Ty} {xs : List Value} (h : List.Forall₂ (fun x T => SelfT O P T x) xs Ts) :
    RelTs (CSame O P) Ts xs xs := by
  induction h with
  | nil => trivial
  | cons h _ ih => exact ⟨.step (cstep_self h), ih⟩

omit [ByResults] in
theorem relTs_at {R : Ty → Value → Value → Prop} {x y : Value} {T : Ty} {Us : List Ty} {us vs : List Value} :
    ∀ {Ts : List Ty} {xs : List Value}, Ts.length = xs.length →
      RelTs R (Ts ++ T :: Us) (xs ++ x :: us) (xs ++ y :: vs) → R T x y
  | [], [], _, h => h.1
  | _ :: Ts, _ :: xs, hl, h => relTs_at (Ts := Ts) (xs := xs) (by simpa using hl) h.2
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- Tuples with a component of infinitely many classes are of infinitely many classes. -/
theorem InfT.tuple {Ts Us : List Ty} {A : Ty} {xs ys : List Value}
    (h1 : List.Forall₂ (fun x T => SelfT O P T x) xs Ts) (h2 : List.Forall₂ (fun x T => SelfT O P T x) ys Us)
    (h : InfT O P A) : InfT O P (.TupleType (Ts ++ A :: Us)) := by
  obtain ⟨g, hg, hi⟩ := h
  refine ⟨fun n => .TupleV (xs ++ g n :: ys), fun n => (csame_self (csame_tuple (relTs_of_selfT
    (List.rel_append h1 (.cons (hg n) h2))))).1, fun m n h => hi m n ?_⟩
  obtain ⟨_, _, e1, e2, h⟩ := csame_tuple_inv h
  cases e1; cases e2
  exact relTs_at h1.length_eq.symm h

/-! ## The check of a type -/

/-- The values of the type `T` can hold any value of the type `A`: they are values of `A`, or tuples,
sets, maps and data that hold such values. -/
def nestTy (cs : List Constructor) (ss : List ADTSort) (val : Ty → Bool) (A : Ty) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => tyBeq T A || match T with
    | .TupleType Ts => Ts.all val && Ts.any (nestTy cs ss val A n)
    | .SetType B => nestTy cs ss val A n B
    | .MapType _ B => nestTy cs ss val A n B
    | .ADTType s tps => cs.any fun
      | .Constructor c _ _ => match ctorTys cs ss s tps c with
        | some Fs => (erase_all Fs).all val && (erase_all Fs).any (nestTy cs ss val A n)
        | none => false
    | _ => false

mutual
/-- There are values of two classes at the type `T`, given the types `val` that have a value: found at a
depth of at most `n`. -/
def twoTy (cs : List Constructor) (ss : List ADTSort) (val : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => infTy cs ss val n T || match T with
    | .BooleanType => true
    | .TupleType Ts => Ts.all val && Ts.any (twoTy cs ss val n)
    | .MapType A B => foTy ss (foSorts cs ss) (.MapType A B) && twoTy cs ss val n B
    | .FunctionType Ts U => Ts.all val && twoTy cs ss val n U
    | .SetType A => foTy ss (foSorts cs ss) A && val A
    | _ => false
/-- There are values of infinitely many classes at the type `T`: numbers, strings and values of type
parameters, tuples, sets, maps and data of such values, data that can hold any other value of their
type, and functions with such results, or that tell such arguments from each other. -/
def infTy (cs : List Constructor) (ss : List ADTSort) (val : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .IntegerType | .RealType | .StringType | .TypeParameter _ => true
    | .TupleType Ts => Ts.all val && Ts.any (infTy cs ss val n)
    | .SetType A => foTy ss (foSorts cs ss) A && infTy cs ss val n A
    | .MapType A B => foTy ss (foSorts cs ss) (.MapType A B) && (infTy cs ss val n B ||
      infTy cs ss val n A && twoTy cs ss val n B)
    | .FunctionType Ts U => Ts.all val && (infTy cs ss val n U ||
      twoTy cs ss val n U && Ts.any fun A => foTy ss (foSorts cs ss) A &&
        compTy (compSorts cs ss) A && infTy cs ss val n A)
    | .ADTType s tps => foTy ss (foSorts cs ss) (.ADTType s tps) && cs.any fun
      | .Constructor c _ _ => match ctorTys cs ss s tps c with
        | some Fs => (erase_all Fs).all val && ((erase_all Fs).any (infTy cs ss val n) ||
          val (.ADTType s tps) && (erase_all Fs).any (nestTy cs ss val (.ADTType s tps) n))
        | none => false
    | _ => false
end

/-- What the types of `ok` say of the values of the classes, for `infTy_sound`: those of `val` have one,
and the functions of `constV` and `testF` are values of theirs. -/
structure FnVals (O : Oracle) (P : Program) (ok : Ty → Prop) (val : Ty → Bool) : Prop where
  value : ∀ {T}, ok T → val T = true → ∃ v, SelfT O P T v
  fo : ∀ {T v}, ok T → FoTy P T → TCV O P T v → SelfT O P T v
  tuple : ∀ {Ts}, ok (.TupleType Ts) → ∀ T ∈ Ts, ok T
  set : ∀ {A}, ok (.SetType A) → ok A
  map : ∀ {A B}, ok (.MapType A B) → ok A ∧ ok B
  adt : ∀ {s tps c Fs}, ok (.ADTType s tps) → FoTy P (.ADTType s tps) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ F ∈ erase_all Fs, ok F
  fn : ∀ {Ts U}, ok (.FunctionType Ts U) → (∀ T ∈ Ts, ok T) ∧ ok U
  const : ∀ {Ts U v}, ok (.FunctionType Ts U) → SelfT O P U v → SelfT O P (.FunctionType Ts U) (constV Ts v)
  test : ∀ {Ts A Us U v a b}, ok (.FunctionType (Ts ++ A :: Us) U) → FoTy P A →
    compTy (compSorts (pCs P) (pSs P)) A = true → SelfT O P A v → SelfT O P U a → SelfT O P U b →
      SelfT O P (.FunctionType (Ts ++ A :: Us) U) (testF Ts A Us v a b)

section
variable {ok : Ty → Prop} {val : Ty → Bool}

theorem FnVals.values (h : FnVals O P ok val) : ∀ {Ts : List Ty}, (∀ T ∈ Ts, ok T) → Ts.all val = true →
    ∃ xs, List.Forall₂ (fun x T => SelfT O P T x) xs Ts
  | [], _, _ => ⟨[], .nil⟩
  | T :: Ts, hk, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨x, hx⟩ := h.value (hk T (.head _)) hv.1
    obtain ⟨xs, hxs⟩ := h.values (fun T hT => hk T (.tail _ hT)) hv.2
    exact ⟨x :: xs, .cons hx hxs⟩

/-- Values of the types around one of a list. -/
theorem FnVals.around (h : FnVals O P ok val) {Ts : List Ty} (hk : ∀ T ∈ Ts, ok T) (hv : Ts.all val = true)
    {A : Ty} (hA : A ∈ Ts) : ∃ Us Vs xs ys, Ts = Us ++ A :: Vs ∧
      List.Forall₂ (fun x T => SelfT O P T x) xs Us ∧ List.Forall₂ (fun x T => SelfT O P T x) ys Vs := by
  obtain ⟨Us, Vs, rfl⟩ := List.append_of_mem hA
  simp only [List.all_append, List.all_cons, Bool.and_eq_true] at hv
  obtain ⟨xs, hx⟩ := h.values (fun T hT => hk T (by simp [hT])) hv.1
  obtain ⟨ys, hy⟩ := h.values (fun T hT => hk T (by simp [hT])) hv.2.2
  exact ⟨Us, Vs, xs, ys, rfl, hx, hy⟩

theorem selfTs_of {xs : List Value} {Ts : List Ty} (h : List.Forall₂ (fun x T => SelfT O P T x) xs Ts) :
    SelfTs O P Ts xs := by
  induction h with
  | nil => exact selfsW_nil
  | cons h _ ih => exact selfsW_cons h ih

theorem SelfTs.tcvl {Ts : List Ty} {xs : List Value} (h : SelfTs O P Ts xs) : TCVL O P Ts xs :=
  (h O world_self).1

omit [ByResults] in
/-- A set of one value of type-checked closures is one. -/
theorem tcv_single {A : Ty} {v : Value} (h : TCV O P A v) : TCV O P (.SetType A) (.SetV A [v]) :=
  .set (.cons h .nil) (by simp [storedOk, prims_distinct, mem_value])

/-! ### Values that hold values -/

omit [ByResults] in
theorem canonD_adt_lt {c : Id} {t : List Ty} {xs : List Value} {v : Value} (h : v ∈ xs) :
    sizeOf (canonD v) < sizeOf (canonD (.ADTV c t xs)) := by
  have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := canonD) h)
  simp only [canonD, canonDs_eq_map, Value.ADTV.sizeOf_spec]
  omega

omit [ByResults] in
theorem canonD_tuple_lt {xs : List Value} {v : Value} (h : v ∈ xs) :
    sizeOf (canonD v) < sizeOf (canonD (.TupleV xs)) := by
  have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := canonD) h)
  simp only [canonD, canonDs_eq_map, Value.TupleV.sizeOf_spec]
  omega

open Classical in
omit [ByResults] in
theorem canonD_single_lt {t : Ty} {v : Value} : sizeOf (canonD v) < sizeOf (canonD (.SetV t [v])) := by
  simp only [canonD, Value.SetV.sizeOf_spec]
  have := List.sizeOf_lt_of_mem ((sortV_perm _).mem_iff.mpr (List.mem_dedup.mpr
    (show canonD v ∈ canonDs [v] by simp [canonDs])))
  omega

omit [ByResults] in
theorem canonD_dflt_lt {k t : Ty} {v : Value} : sizeOf (canonD v) < sizeOf (canonD (.MapV k t [] v)) := by
  simp only [canonD, Value.MapV.sizeOf_spec]
  omega

omit [ByResults] in
/-- A map without entries, of type-checked closures, is one. -/
theorem tcv_dflt {A B : Ty} {v : Value} (h : TCV O P B v) : TCV O P (.MapType A B) (.MapV A B [] v) :=
  .map .nil h ⟨by simp [storedOk, map_keys, prims_distinct], rfl⟩

omit [ByResults] in
theorem forall₂_tcvl {xs : List Value} {Ts : List Ty} (h : List.Forall₂ (fun x T => TCV O P T x) xs Ts) :
    TCVL O P Ts xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-- Data one of whose fields can hold any value of the type `A`: a larger one for each. -/
theorem nestTy_ctor (hV : FnVals O P ok val) {A : Ty} {n : Nat} {s c : Id} {tps Fs : List Ty}
    (hk : ok (.ADTType s tps)) (hF : FoTy P (.ADTType s tps))
    (hFs : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : (erase_all Fs).all val = true ∧ (erase_all Fs).any (nestTy (pCs P) (pSs P) val A n) = true)
    (ih : ∀ T, ok T → FoTy P T → nestTy (pCs P) (pSs P) val A n T = true → ∀ v, TCV O P A v →
      ∃ w, TCV O P T w ∧ sizeOf (canonD v) ≤ sizeOf (canonD w)) (v : Value) (hv : TCV O P A v) :
    ∃ w, TCV O P (.ADTType s tps) w ∧ sizeOf (canonD v) < sizeOf (canonD w) := by
  obtain ⟨B, hB, hi⟩ := List.any_eq_true.mp h.2
  have hk' := hV.adt hk hF hFs
  obtain ⟨Us, Vs, xs, ys, he, hx, hy⟩ := hV.around hk' h.1 hB
  obtain ⟨w, hw, hl⟩ := ih B (hk' B hB) (foTys_mem (ctorTys_foTys hFs hF) B hB) hi v hv
  exact ⟨.ADTV c tps (xs ++ w :: ys), .adt hFs (he ▸ forall₂_tcvl (List.rel_append
    (hx.imp fun _ _ h => h.tcv) (.cons hw (hy.imp fun _ _ h => h.tcv)))) rfl,
    Nat.lt_of_le_of_lt hl (canonD_adt_lt (by simp))⟩

/-- A first-order type where each value has a larger one has infinitely many classes. -/
theorem InfT.grow {T : Ty} (hT : FoTy P T) (hs : ∀ {v}, TCV O P T v → SelfT O P T v) {v : Value}
    (hv : TCV O P T v) (h : ∀ v, TCV O P T v → ∃ w, TCV O P T w ∧ sizeOf (canonD v) < sizeOf (canonD w)) :
    InfT O P T := by
  choose f hf hl using h
  let g : Nat → { v // TCV O P T v } := fun n => n.rec ⟨v, hv⟩ fun _ v => ⟨f v.1 v.2, hf v.1 v.2⟩
  have hm : StrictMono fun n => sizeOf (canonD (g n).1) :=
    strictMono_nat_of_lt_succ fun n => hl (g n).1 (g n).2
  exact .fo hT (g := fun n => (g n).1) (fun n => hs (g n).2) fun m n h => hm.injective (by simp only [h])

/-- What `nestTy` finds: a value of the type `T` for each value of the type `A`, whose normal form is not
smaller. -/
theorem nestTy_sound (hV : FnVals O P ok val) {A : Ty} : ∀ n T, ok T → FoTy P T →
    nestTy (pCs P) (pSs P) val A n T = true → ∀ v, TCV O P A v →
      ∃ w, TCV O P T w ∧ sizeOf (canonD v) ≤ sizeOf (canonD w) := by
  intro n
  induction n with
  | zero => intro T _ _ h; simp [nestTy] at h
  | succ n ih =>
    intro T hk hF h v hv
    simp only [nestTy, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain rfl := tyBeq_eq _ _ h
      exact ⟨v, hv, Nat.le_refl _⟩
    cases T <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    case TupleType Ts =>
      obtain ⟨B, hB, hi⟩ := List.any_eq_true.mp h.2
      obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.tuple hk) h.1 hB
      obtain ⟨w, hw, hl⟩ := ih B (hV.tuple hk B hB) (foTys_mem (by simpa [FoTy, foTy] using hF) B hB) hi v hv
      exact ⟨.TupleV (xs ++ w :: ys),
        .tuple (forall₂_tcvl (List.rel_append (hx.imp fun _ _ h => h.tcv) (.cons hw (hy.imp fun _ _ h => h.tcv)))),
        Nat.le_of_lt (Nat.lt_of_le_of_lt hl (canonD_tuple_lt (by simp)))⟩
    case SetType B =>
      obtain ⟨w, hw, hl⟩ := ih B (hV.set hk) (by simpa [FoTy, foTy] using hF) h v hv
      exact ⟨_, tcv_single hw, Nat.le_of_lt (Nat.lt_of_le_of_lt hl canonD_single_lt)⟩
    case MapType K B =>
      have hF : FoTy P K ∧ FoTy P B := by simpa [FoTy, foTy] using hF
      obtain ⟨w, hw, hl⟩ := ih B (hV.map hk).2 hF.2 h v hv
      exact ⟨_, tcv_dflt hw, Nat.le_of_lt (Nat.lt_of_le_of_lt hl canonD_dflt_lt)⟩
    case ADTType s tps =>
      obtain ⟨⟨c, _, _⟩, -, h⟩ := List.any_eq_true.mp h
      split at h
      · next Fs hFs =>
        obtain ⟨w, hw, hl⟩ := nestTy_ctor hV hk hF hFs (by simpa using h) (fun B hB hBF => ih B hB hBF) v hv
        exact ⟨w, hw, Nat.le_of_lt hl⟩
      · cases h

/-- What `infTy` and `twoTy` find. -/
theorem infTy_sound (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hV : FnVals O P ok val) :
    ∀ n T, ok T → (infTy (pCs P) (pSs P) val n T = true → InfT O P T) ∧
      (twoTy (pCs P) (pSs P) val n T = true →
        ∃ a b, SelfT O P T a ∧ SelfT O P T b ∧ ¬ CSame O P T a b) := by
  have two : ∀ {T}, InfT O P T → ∃ a b, SelfT O P T a ∧ SelfT O P T b ∧ ¬ CSame O P T a b :=
    fun ⟨g, hg, hi⟩ => ⟨g 0, g 1, hg 0, hg 1, fun h => by cases hi 0 1 h⟩
  intro n
  induction n with
  | zero => intro T _; simp [infTy, twoTy]
  | succ n ih =>
    intro T hk
    have hinf : infTy (pCs P) (pSs P) val (n + 1) T = true → InfT O P T := by
      intro h
      cases T <;> simp only [infTy, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
      case IntegerType =>
        exact .fo (g := fun n => .IntV n) (by simp [FoTy, foTy])
          (fun n => hV.fo hk (by simp [FoTy, foTy]) (.base (by simp [baseV]))) fun m n h => by
            simpa [canonD] using h
      case RealType =>
        exact .fo (g := fun n => .RealV n 1) (by simp [FoTy, foTy])
          (fun n => hV.fo hk (by simp [FoTy, foTy]) (.base (by
            have : gcd (Semantics.abs n) 1 = 1 := by rw [gcd]; simp [gcd]
            simp [baseV, value_in_range, this]))) fun m n h => by
            simpa [canonD] using h
      case StringType =>
        exact .fo (g := fun n => .StringV (List.replicate n 97)) (by simp [FoTy, foTy])
          (fun n => hV.fo hk (by simp [FoTy, foTy]) (.base (by
            have : valid_chars (List.replicate n 97) = true := by
              induction n with
              | zero => simp [valid_chars]
              | succ n ih => simp [List.replicate_succ, valid_chars, ih]
            simp [baseV, value_in_range, this]))) fun m n h => by
            have := congrArg List.length (by simpa only [canonD, Value.StringV.injEq] using h)
            simpa using this
      case TypeParameter x =>
        exact .fo (g := fun n => .GenericV x n) (by simp [FoTy, foTy])
          (fun n => hV.fo hk (by simp [FoTy, foTy]) (.base (by simp [baseV]))) fun m n h => by
            simpa [canonD] using h
      case TupleType Ts =>
        obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h.2
        obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.tuple hk) h.1 hA
        exact .tuple hx hy ((ih A (hV.tuple hk A hA)).1 hi)
      case SetType A =>
        obtain ⟨g, hg, hi⟩ := (ih A (hV.set hk)).1 h.2
        have hF : FoTy P (.SetType A) := by simpa [FoTy, foTy] using h.1
        refine .fo hF (g := fun n => .SetV A [g n]) (fun n => hV.fo hk hF (tcv_single (hg n).tcv))
          fun m n he => hi m n ?_
        obtain ⟨y, hy, e⟩ := (canonD_set_eq.mp he).1 _ (.head _)
        obtain rfl := List.mem_singleton.mp hy
        exact .step ⟨hg m, hg n, .inl (both_fo h.1 (tcv_valTy (hg m).tcv) (tcv_valTy (hg n).tcv) e.symm)⟩
      case MapType A B =>
        obtain ⟨hF, h⟩ := h
        have hF' : FoTy P A ∧ FoTy P B := by simpa [FoTy, foTy] using hF
        rcases h with h | ⟨h, h2⟩
        · obtain ⟨g, hg, hi⟩ := (ih B (hV.map hk).2).1 h
          exact .fo hF (g := fun n => .MapV A B [] (g n)) (fun n => hV.fo hk hF (tcv_dflt (hg n).tcv))
            fun m n he => hi m n (.step ⟨hg m, hg n, .inl (both_fo hF'.2 (tcv_valTy (hg m).tcv)
              (tcv_valTy (hg n).tcv) (canonD_map_eq.mp he).1)⟩)
        · obtain ⟨g, hg, hi⟩ := (ih A (hV.map hk).1).1 h
          obtain ⟨a, b, ha, hb, hab⟩ := (ih B (hV.map hk).2).2 h2
          have hab : canonD a ≠ canonD b := fun e => hab (.step ⟨ha, hb, .inl (both_fo hF'.2
            (tcv_valTy ha.tcv) (tcv_valTy hb.tcv) e)⟩)
          refine .fo hF (g := fun n => .MapV A B [.MapEntry (g n) a] b) (fun n => hV.fo hk hF
            (.map (.cons (hg n).tcv ha.tcv .nil) hb.tcv
              ⟨by simp [storedOk, map_keys, prims_distinct, mem_value], rfl⟩)) fun m n he => hi m n ?_
          have e : canonD (g m) = canonD (g n) := by
            simpa [canonD, canonDE, firstKeys, sortE, entryVal, hab] using he
          exact .step ⟨hg m, hg n, .inl (both_fo hF'.1 (tcv_valTy (hg m).tcv) (tcv_valTy (hg n).tcv) e)⟩
      case ADTType s tps =>
        obtain ⟨hF, h⟩ := h
        obtain ⟨⟨c, _, _⟩, -, h⟩ := List.any_eq_true.mp h
        split at h
        · next Fs hFs =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨hv, h | ⟨hs, h⟩⟩ := h
          rotate_left
          · obtain ⟨v, hs⟩ := hV.value hk hs
            exact .grow hF (hV.fo hk hF) hs.tcv
              (nestTy_ctor hV hk hF hFs ⟨hv, h⟩ (nestTy_sound hV n))
          obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h
          have hk' := hV.adt hk hF hFs
          obtain ⟨Us, Vs, xs, ys, he, hx, hy⟩ := hV.around hk' hv hA
          have hAF : FoTy P A := foTys_mem (ctorTys_foTys hFs hF) A hA
          obtain ⟨g, hg, hi⟩ := (ih A (hk' A hA)).1 hi
          refine .fo hF (g := fun n => .ADTV c tps (xs ++ g n :: ys)) (fun n => hV.fo hk hF
            (.adt hFs (he ▸ (selfTs_of (List.rel_append hx (.cons (hg n) hy))).tcvl) rfl)) fun m n e => hi m n ?_
          simp only [canonD, Value.ADTV.injEq, canonDs_eq_map, List.map_append, List.map_cons, true_and,
            List.append_cancel_left_eq, List.cons.injEq, and_true] at e
          exact .step ⟨hg m, hg n, .inl (both_fo hAF (tcv_valTy (hg m).tcv) (tcv_valTy (hg n).tcv) e)⟩
        · cases h
      case FunctionType Ts U =>
        obtain ⟨hv, h | ⟨h2, h⟩⟩ := h
        · obtain ⟨xs, hx⟩ := hV.values (hV.fn hk).1 hv
          exact .const hO hTW (fun v => hV.const hk) (selfTs_of hx) hx.length_eq.symm ((ih U (hV.fn hk).2).1 h)
        · obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true] at hi
          obtain ⟨⟨hF, hc⟩, hi⟩ := hi
          obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.fn hk).1 hv hA
          obtain ⟨a, b, ha, hb, hab⟩ := (ih U (hV.fn hk).2).2 h2
          obtain ⟨g, hg, hi⟩ := (ih A ((hV.fn hk).1 A hA)).1 hi
          exact .test hO hTW hF hx.length_eq.symm hy.length_eq.symm (fun v hv => hV.test hk hF hc hv ha hb)
            (fun v hv => selfTs_of (List.rel_append hx (.cons hv hy))) hab hg fun m n e => hi m n
              (.step ⟨hg m, hg n, .inl (both_fo hF (tcv_valTy (hg m).tcv) (tcv_valTy (hg n).tcv) e)⟩)
    refine ⟨hinf, fun h => ?_⟩
    simp only [twoTy, Bool.or_eq_true] at h
    rcases h with h | h
    · exact two ((ih T hk).1 h)
    cases T <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    case BooleanType =>
      have hs : ∀ b, SelfT O P .BooleanType (.BoolV b) := fun b =>
        hV.fo hk (by simp [FoTy, foTy]) (.base (by simp [baseV]))
      exact ⟨_, _, hs true, hs false, fun h => by simpa [canonD] using csame_fo (by simp [FoTy, foTy]) h⟩
    case TupleType Ts =>
      obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h.2
      obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.tuple hk) h.1 hA
      obtain ⟨a, b, ha, hb, hab⟩ := (ih A (hV.tuple hk A hA)).2 hi
      have hs : ∀ {v}, SelfT O P A v → SelfT O P (.TupleType (Us ++ A :: Vs)) (.TupleV (xs ++ v :: ys)) :=
        fun hv => (csame_self (csame_tuple (relTs_of_selfT (List.rel_append hx (.cons hv hy))))).1
      refine ⟨_, _, hs ha, hs hb, fun h => hab ?_⟩
      obtain ⟨_, _, e1, e2, h⟩ := csame_tuple_inv h
      cases e1; cases e2
      exact relTs_at hx.length_eq.symm h
    case SetType A =>
      obtain ⟨v, hv⟩ := hV.value (hV.set hk) h.2
      have hF : FoTy P (.SetType A) := by simpa [FoTy, foTy] using h.1
      refine ⟨.SetV A [v], .SetV A [], hV.fo hk hF (tcv_single hv.tcv),
        hV.fo hk hF (.set .nil (by simp [storedOk, prims_distinct])), fun h => ?_⟩
      obtain ⟨y, hy, -⟩ := (canonD_set_eq.mp (csame_fo hF h)).1 _ (.head _)
      cases hy
    case MapType A B =>
      obtain ⟨a, b, ha, hb, hab⟩ := (ih B (hV.map hk).2).2 h.2
      have hF : FoTy P (.MapType A B) := h.1
      have hF' : FoTy P A ∧ FoTy P B := by simpa [FoTy, foTy] using hF
      exact ⟨_, _, hV.fo hk hF (tcv_dflt ha.tcv), hV.fo hk hF (tcv_dflt hb.tcv), fun h => hab (.step ⟨ha, hb,
        .inl (both_fo hF'.2 (tcv_valTy ha.tcv) (tcv_valTy hb.tcv) (canonD_map_eq.mp (csame_fo hF h)).1)⟩)⟩
    case FunctionType Ts U =>
      obtain ⟨xs, hx⟩ := hV.values (hV.fn hk).1 h.1
      obtain ⟨a, b, ha, hb, hab⟩ := (ih U (hV.fn hk).2).2 h.2
      refine ⟨_, _, hV.const hk ha, hV.const hk hb, fun h => hab ?_⟩
      obtain ⟨k, c, hc, hac⟩ := (csame_apply_fun hO hTW (selfTs_of hx) h).1 _ _ (constV_apply hx.length_eq.symm)
      rwa [apply_ok_unique hO hc (constV_apply hx.length_eq.symm)] at hac

/-- What `infTy` asks of the values holds where the classes don't go by results, for the types without
refinements. -/
theorem fnVals_off (hO : O.Sound) (hTW : O.TypingWF P) (off : ¬ByResults.on) :
    FnVals O P (fun T => erase T = T) (hasValue (pCs P) (pSs P)) := by
  have hs : ∀ {T v}, TCV O P T v → SelfT O P T v := fun h => selfT_of_tcv h fun on => (off on).elim
  exact {
    value := fun {T} hT h => by
      obtain ⟨v, hv, -⟩ := hasValue_typed hO hTW T h
      exact ⟨v, hs (hT ▸ hv)⟩
    fo := fun _ _ h => hs h
    tuple := fun h T hT => forall_of_erase_all (by simpa [erase] using h) T hT
    set := fun h => by simpa [erase] using h
    map := fun h => by simpa [erase] using h
    adt := fun _ _ _ F hF => forall_of_erase_all (erase_all_erase_all _) F hF
    fn := fun h => by
      simp only [erase, Ty.FunctionType.injEq] at h
      exact ⟨fun T hT => forall_of_erase_all h.1 T hT, h.2⟩
    const := fun {Ts U v} h hv => by
      simp only [erase, Ty.FunctionType.injEq] at h
      have := tcv_constV (O := O) (P := P) (Ts := Ts) (U := U) (h.2.symm ▸ hv.tcv)
      exact hs (by rwa [h.1, h.2] at this)
    test := fun h _ hc hv ha hb => by
      simp only [erase, Ty.FunctionType.injEq] at h
      exact hs (testF_tcv h.1 h.2 hc hv.tcv ha.tcv hb.tcv) }

/-! ## Where the classes go by results -/

mutual
/-- The checker knows a value of the type `T` that is related to itself where the classes go by
results: first-order types, functions that have a default value, and tuples of these. -/
def selfVal (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => selfVals cs ss Ts
  | .FunctionType Ts U => (dfltV cs ss (.FunctionType Ts U)).isSome
  | T => foTy ss (foSorts cs ss) T && hasValue cs ss T
/-- `selfVal` of each type. -/
def selfVals (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => selfVal cs ss T && selfVals cs ss Ts
end

omit [ByResults] in
theorem selfVals_all {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    selfVals cs ss Ts = true → ∀ T ∈ Ts, selfVal cs ss T = true
  | T :: Ts, h, U, hU => by
    simp only [selfVals, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact h.1
    · exact selfVals_all h.2 U hU

theorem selfVal_ok (hO : O.Sound) (hTW : O.TypingWF P) : ∀ T, erase T = T → perTy P T = true →
    selfVal (pCs P) (pSs P) T = true → ∃ v, PerS O P T v v
  | .TupleType Ts, hE, hp, h => by
    simp only [selfVal] at h
    simp only [perTy, perTys_iff] at hp
    simp only [erase, Ty.TupleType.injEq] at hE
    have hE := forall_of_erase_all hE
    have key : ∀ Us : List Ty, (∀ T ∈ Us, T ∈ Ts) → ∃ xs, PerL (fnSpec O P) Us xs xs := by
      intro Us
      induction Us with
      | nil => exact fun _ => ⟨[], by simp [PerL]⟩
      | cons U Us ih =>
        intro hm
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        obtain ⟨v, hv⟩ := selfVal_ok hO hTW U (hE U hU) (hp U hU) (selfVals_all h U hU)
        obtain ⟨xs, hx⟩ := ih fun T hT => hm T (.tail _ hT)
        exact ⟨v :: xs, by simp only [PerL]; exact ⟨hv, hx⟩⟩
    obtain ⟨xs, hx⟩ := key Ts fun _ h => h
    exact ⟨.TupleV xs, by simp only [PerT]; exact ⟨xs, xs, rfl, rfl, hx⟩⟩
  | .FunctionType Ts U, hE, hp, h => by
    simp only [selfVal] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    have := dfltPer_of (P := P) hO hTW.admits (.FunctionType Ts U) v
    rw [hE] at this
    exact ⟨v, this hp hv⟩
  | .IntegerType, hE, _, h | .BooleanType, hE, _, h | .UnitType, hE, _, h | .CharType, hE, _, h
  | .RealType, hE, _, h | .StringType, hE, _, h | .BVType _ _, hE, _, h | .FPType _ _, hE, _, h
  | .RoundingModeType, hE, _, h | .TypeParameter _, hE, _, h | .SetType _, hE, _, h
  | .BagType _, hE, _, h | .MapType _ _, hE, _, h | .ADTType _ _, hE, _, h | .PropType, hE, _, h
  | .PiType _ _, hE, _, h | .SigmaType _ _, hE, _, h | .RefinementType _ _ _, hE, _, h => by
    simp only [selfVal, Bool.and_eq_true] at h
    obtain ⟨v, hv, -⟩ := hasValue_typed hO hTW _ h.2
    exact ⟨v, perT_self_fo h.1 (hE ▸ hv)⟩
termination_by T => sizeOf T

omit [ByResults] in
/-- Related arguments around one. -/
theorem perL_around {S : FnSpec O P} {A : Ty} {Us : List Ty} : ∀ {Ts : List Ty} {xs ys : List Value},
    PerL S (Ts ++ A :: Us) xs ys → ∃ x1 v x2 y1 w y2, xs = x1 ++ v :: x2 ∧ ys = y1 ++ w :: y2 ∧
      Ts.length = x1.length ∧ Ts.length = y1.length ∧ Us.length = x2.length ∧ Us.length = y2.length ∧
      PerT S A v w
  | [], x :: xs, y :: ys, h => by
    simp only [List.nil_append, PerL] at h
    exact ⟨[], x, xs, [], y, ys, rfl, rfl, rfl, rfl, tcvl_length (perL_tcvl h.2),
      tcvl_length (perL_tcvl (perL_symm h.2)), h.1⟩
  | T :: Ts, x :: xs, y :: ys, h => by
    simp only [List.cons_append, PerL] at h
    obtain ⟨x1, v, x2, y1, w, y2, rfl, rfl, h1, h2, h3, h4, h5⟩ := perL_around h.2
    exact ⟨x :: x1, v, x2, y :: y1, w, y2, rfl, rfl, by simp [h1], by simp [h2], h3, h4, h5⟩
  | [], [], _, h | [], _ :: _, [], h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [PerL] at h

/-- What `infTy` asks of the values holds where the classes go by results, for the types that these
speak of. -/
theorem fnVals_on (hO : O.Sound) (hTW : O.TypingWF P) :
    FnVals O P (fun T => erase T = T ∧ perTy P T = true) (selfVal (pCs P) (pSs P)) := by
  have hs : ∀ {T v}, PerS O P T v v → SelfT O P T v := fun h => selfT_of_tcv (perT_tcv _ _ _ h) fun _ => h
  have hfn : ∀ {Ts U}, erase (.FunctionType Ts U) = .FunctionType Ts U ∧ perTy P (.FunctionType Ts U) = true →
      (erase_all Ts = Ts ∧ erase U = U) ∧ perTys P Ts = true ∧ perTy P U = true := fun h => by
    simpa [erase, perTy] using h
  have hadm : ∀ {Ts U v}, erase (.FunctionType Ts U) = .FunctionType Ts U ∧ perTy P (.FunctionType Ts U) = true →
      TCV O P (.FunctionType Ts U) v → (fnSpec O P).adm (.FunctionType Ts U) v := fun h ht => by
    have := (admissible_iff_tcv hO.toSoundRest (T := .FunctionType _ _)).2 (h.1.symm ▸ ht)
    obtain ⟨_, _, _, rfl⟩ := tcv_closure ht
    exact ⟨h.1, h.2, by simp [admitted, this, hTW.admits], ht⟩
  exact {
    value := fun {T} hT h => by
      obtain ⟨v, hv⟩ := selfVal_ok hO hTW T hT.1 hT.2 h
      exact ⟨v, hs hv⟩
    fo := fun _ hF h => hs (perT_self_fo hF h)
    tuple := fun h T hT => ⟨forall_of_erase_all (by simpa [erase] using h.1) T hT, by
      have := h.2; simp only [perTy, perTys_iff] at this; exact this T hT⟩
    set := fun {A} h => ⟨by simpa [erase] using h.1, perTy_of_fo A (by simpa [perTy, foTy] using h.2)⟩
    map := fun {A B} h => by
      have hF : foTy (pSs P) (foSorts (pCs P) (pSs P)) A = true ∧ foTy (pSs P) (foSorts (pCs P) (pSs P)) B = true := by
        simpa [perTy, foTy] using h.2
      have hE : erase A = A ∧ erase B = B := by simpa [erase] using h.1
      exact ⟨⟨hE.1, perTy_of_fo A hF.1⟩, hE.2, perTy_of_fo B hF.2⟩
    adt := fun _ hF hFs F hF' => ⟨forall_of_erase_all (erase_all_erase_all _) F hF',
      perTy_of_fo F (foTys_mem (ctorTys_foTys hFs hF) F hF')⟩
    fn := fun h => ⟨fun T hT => ⟨forall_of_erase_all (hfn h).1.1 T hT, perTys_iff.mp (hfn h).2.1 T hT⟩,
      (hfn h).1.2, (hfn h).2.2⟩
    const := fun {Ts U v} h hv => by
      have ht := tcv_constV (O := O) (P := P) (Ts := Ts) (U := U) ((hfn h).1.2.symm ▸ hv.tcv)
      rw [(hfn h).1.1, (hfn h).1.2] at ht
      refine selfT_of_tcv ht fun on => ?_
      simp only [PerT]
      refine ⟨hadm h ht, hadm h ht, fun xs ys hx => ?_⟩
      have h1 := constV_apply (O := O) (P := P) (v := v) (tcvl_length (perL_tcvl hx))
      have h2 := constV_apply (O := O) (P := P) (v := v) (tcvl_length (perL_tcvl (perL_symm hx)))
      exact ⟨fun _ => ⟨_, _, h1⟩, fun n r hr => ⟨_, _, h2, apply_ok_unique hO h1 hr ▸ hv.per on⟩,
        fun n r hr => ⟨_, _, h1, apply_ok_unique hO h2 hr ▸ hv.per on⟩⟩
    test := fun {Ts A Us U v a b} h hF hc hv ha hb => by
      have ht := testF_tcv (hfn h).1.1 (hfn h).1.2 hc hv.tcv ha.tcv hb.tcv
      refine selfT_of_tcv ht fun on => ?_
      simp only [PerT]
      refine ⟨hadm h ht, hadm h ht, fun xs ys hx => ?_⟩
      obtain ⟨x1, w, x2, y1, w', y2, rfl, rfl, h1, h2, h3, h4, hw⟩ := perL_around hx
      obtain ⟨n, hn1, hn2⟩ := testF_apply (a := a) (b := b) hO.toSoundRest hF hv.tcv (perT_tcv _ _ _ hw) h1 h3
      obtain ⟨m, hm1, hm2⟩ := testF_apply (a := a) (b := b) hO.toSoundRest hF hv.tcv
        (perT_tcv _ _ _ (perT_symm _ _ _ hw)) h2 h4
      have he := (perT_fo _ _ _ hF hw).2.2
      obtain ⟨r, hr, h1, h2⟩ : ∃ r, PerS O P U r r ∧
          apply O P true n (testF Ts A Us v a b) (x1 ++ w :: x2) = .Ok r ∧
          apply O P true m (testF Ts A Us v a b) (y1 ++ w' :: y2) = .Ok r := by
        by_cases hcv : canonD w = canonD v
        · exact ⟨a, ha.per on, hn1 hcv, hm1 (he ▸ hcv)⟩
        · exact ⟨b, hb.per on, hn2 hcv, hm2 (he ▸ hcv)⟩
      exact ⟨fun _ => ⟨_, _, h1⟩, fun k s hs => ⟨_, _, h2, apply_ok_unique hO h1 hs ▸ hr⟩,
        fun k s hs => ⟨_, _, h1, apply_ok_unique hO h2 hs ▸ hr⟩⟩ }

end

end Inox.Joined
