/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.Admits

/-!
# Unordered pairs of any type satisfy the solver's assumption

The program has the unordered pairs of values of a type `T`, a quotient of ordered pairs by an
equivalence that compares their components with `==`. It has two members, whether a pair holds a
value and whether it holds the same value twice, and a function outside the quotient that calls the
first. The constraints are on a pair of integers, a set of these pairs and a pair of these pairs, so
that the equivalence at one type calls itself, through `==`, at another. The equivalence has no
result on pairs of functions, whose comparison is stuck, so that the laws can only be asked at types
whose values are compared.

The laws are proved for all these types at once, on the pairs of values of the shape of the type
(`Rep`), from the laws on smaller pairs (`laws_of_small`): these make `==` an equivalence on the
components. Not all of these pairs have a type, as a set of `T` may carry another type than `T`, but
all typed ones are among them (`typed_rep`).
-/

namespace Inox.Quotient.Generic
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-- The type of the unordered pairs of `t`. -/
abbrev Q (t : Ty) : Ty := .ADTType "Q" [t]
/-- The type of the ordered pairs of `t`, their representations. -/
abbrev R (t : Ty) : Ty := .ADTType "R" [t]
abbrev T : Ty := .TypeParameter "T"
/-- The type of the unordered pairs of integers. -/
abbrev QI : Ty := Q .IntegerType

/-- The components of a variable. -/
def fst (x : Id) : Expr := .ADTSelector (.Variable x) "a"
def snd (x : Id) : Expr := .ADTSelector (.Variable x) "b"

/-- The ordered pairs are the same up to their order. -/
def eqvBody : Expr :=
  .Or [.And [.Equals (fst "x") (fst "y"), .Equals (snd "x") (snd "y")],
    .And [.Equals (fst "x") (snd "y"), .Equals (snd "x") (fst "y")]]

def hasBody : Expr := .Or [.Equals (.Variable "x") (fst "p"), .Equals (.Variable "x") (snd "p")]
def sameBody : Expr := .Equals (fst "p") (snd "p")
def containsBody : Expr :=
  .FunctionInvocation "has" [T] [.FunctionInvocation "rep" [T] [.Variable "q"], .Variable "x"]

def prog : Program := .Program
  [.FunDef "eqv" ["T"] ["x", "y"] [R T, R T] .BooleanType eqvBody,
    .FunDef "rep" ["T"] ["q"] [Q T] (R T) (.ADTSelector (.Variable "q") "rep"),
    .FunDef "has" ["T"] ["p", "x"] [R T, T] .BooleanType hasBody,
    .FunDef "same" ["T"] ["p"] [R T] .BooleanType sameBody,
    .FunDef "contains" ["T"] ["q", "x"] [Q T, T] .BooleanType containsBody]
  [.Constructor "abs" "Q" [.Param "rep" (R T)],
    .Constructor "pair" "R" [.Param "a" T, .Param "b" T]]
  [.Sort "Q" ["T"] none (some "eqv"), .Sort "R" ["T"] none none] [] .NoFunctionEquality .TotalFunctions

/-- The variables of the constraints: a pair of integers, a set of such pairs and a pair of them. -/
def vars : List (Id × Ty) := [("p", QI), ("s", .SetType QI), ("u", Q QI)]

/-- The constraints `contains(p, 1)`, `same(u)`, `p ∈ s` and `u == {p, {1, 2}}`. -/
def constraints : List Expr := [
  .FunctionInvocation "contains" [.IntegerType] [.Variable "p", .IntegerLiteral 1],
  .FunctionInvocation "same" [QI] [.FunctionInvocation "rep" [QI] [.Variable "u"]],
  .ElementOfSet (.Variable "p") (.Variable "s"),
  .Equals (.Variable "u") (.ADT "abs" [QI] [.ADT "pair" [QI] [.Variable "p",
    .ADT "abs" [.IntegerType] [.ADT "pair" [.IntegerType]
      [.IntegerLiteral 1, .IntegerLiteral 2]]]])]

/-- The sorts whose values are compared, at type arguments whose values are. -/
def E (_ : Bool) (s : Id) : Bool := s == "Q" || s == "R"

/-- The type argument of the calls of a function. -/
def at_ (f : Id) : Ty := if f = "same" then QI else .IntegerType

/-- The functions that are answered by their results, at their type arguments. -/
def A (f : Id) : Option (List Ty) :=
  if f = "has" ∨ f = "same" ∨ f = "contains" then some [at_ f] else none

/-- The types of the values of `Q t`, of `R t` and of the representations of the first. -/
abbrev shQ (t : Ty) : ST := .sh (.adt "Q" [t])
abbrev shR (t : Ty) : ST := .sh (.adt "R" [t])
abbrev rep (t : Ty) : ST := .rep "eqv" [t]

/-- The type environment of the body of a function. -/
def tyEnv (f : Id) : List TypeBinding := [.TypeBinding "T" (at_ f) []]

/-- The types of the members, on representations. -/
inductive Law : Id → List ST → ST → Prop where
  | has : Law "has" [rep .IntegerType, .int] .bool
  | same : Law "same" [rep QI] .bool

/-- The types at which bodies are checked. -/
inductive Body : Id → List ST → ST → Prop where
  | has : Body "has" [shR .IntegerType, .int] .bool
  | same : Body "same" [shR QI] .bool
  | contains : Body "contains" [shQ .IntegerType, .int] .bool

theorem Law.ne {f : Id} {Ts : List ST} {U : ST} (h : Law f Ts U) : f ≠ "rep" := by
  cases h <;> simp

theorem Body.ne {f : Id} {Ts : List ST} {U : ST} (h : Body f Ts U) : f ≠ "rep" := by
  cases h <;> simp

/-- The type that `T` has at type arguments. -/
def arg (θ : List Ty) : Ty := erase (resolveT (bind_types ["T"] θ []) T)

/-- The rules of the check. -/
def D (O : Oracle) : Rules where
  F := fieldShapes prog
  FT c θ := (fieldTys prog c θ).map (stA E)
  RepT _ _ _ := False
  Body f tys Ts U := Body f Ts U ∧ SameTys O tys (tyEnv f)
  Law f tys Ts U := Law f Ts U ∧ SameTys O tys (tyEnv f)
  CLaw c θ g Ts := ∃ t, arg [t] = t ∧ c = "pair" ∧ θ = [t] ∧ g = "eqv" ∧
    Ts = [.sh (shapeT t), .sh (shapeT t)]
  Int _ _ _ _ := False
  Bnd _ _ _ _ := False
  Ext _ := False
  Cap _ := False

/-- An ordered pair of values of `t`. -/
def pair (t : Ty) (a b : Value) : Value := .ADTV "pair" [t] [a, b]

/-- The ordered pairs of values of the shape of a type: the components of the representations of
the pairs at type arguments, whose sort holds them at the type that these give to `T`. -/
inductive Rep (O : Oracle) : Id → List Ty → Value → Prop where
  | pair {θ : List Ty} {a b : Value} :
      HasS O prog (fieldShapes prog) (Rep O) (shapeT (arg [arg θ])) a →
      HasS O prog (fieldShapes prog) (Rep O) (shapeT (arg [arg θ])) b →
      Rep O "eqv" θ (pair (arg θ) a b)

/-! ## The definitions of the program -/

theorem eq_abs {c f : Id} (h : sort_equality prog c = some f) : c = "abs" ∧ f = "eqv" := by
  by_cases e : c = "abs"
  · subst e; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h; exact ⟨rfl, h.symm⟩
  · by_cases e' : c = "pair"
    · subst e'; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h
    · simp [sort_equality, prog, lookup_ctor, e, e'] at h

theorem abs_eq : sort_equality prog "abs" = some "eqv" := by
  simp [sort_equality, prog, lookup_ctor, lookup_sort]
theorem abs_sort : ctorSort prog "abs" = some "Q" := by simp [ctorSort, prog, lookup_ctor]
theorem pair_eq : sort_equality prog "pair" = none := by
  simp [sort_equality, prog, lookup_ctor, lookup_sort]
theorem pair_sort : ctorSort prog "pair" = some "R" := by simp [ctorSort, prog, lookup_ctor]

theorem of_sort {c s : Id} (h : ctorSort prog c = some s) :
    (c = "abs" ∧ s = "Q") ∨ (c = "pair" ∧ s = "R") := by
  by_cases e : c = "abs"
  · subst e; rw [abs_sort] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · by_cases e' : c = "pair"
    · subst e'; rw [pair_sort] at h; cases h; exact .inr ⟨rfl, rfl⟩
    · simp [ctorSort, prog, lookup_ctor, e, e'] at h

theorem fields_abs (θ : List Ty) : fieldTys prog "abs" θ = some [R (arg θ)] := by
  have e : ∀ tys, resolveT tys (R T) = R (resolveT tys T) := fun tys => by
    generalize e : resolveT tys T = u
    rw [resolveT]; simp only [resolveA, e]
  simp only [fieldTys, prog, lookup_ctor, lookup_sort, param_types, arg, dite_true, resolveA, e,
    erase_all, erase]
theorem fields_pair (θ : List Ty) : fieldTys prog "pair" θ = some [arg θ, arg θ] := by
  simp [fieldTys, prog, lookup_ctor, lookup_sort, param_types, resolveA, erase_all, arg]

theorem arg_int : arg [.IntegerType] = .IntegerType := by
  simp [arg, bind_types, resolveT, lookup_type]
theorem arg_QI : arg [QI] = QI := by
  simp [arg, bind_types, resolveT, resolveA, lookup_type, erase, erase_all]

theorem sortsCmp : SortsCmp E prog where
  weak _ h := h
  fields b c s tps ts hs _ ht _ hf := by
    have h : ∀ b, cmpT E b (arg tps) = true := fun b => by
      have := cmpT_bind (E := E) (fun _ h => h) ["T"] ht (t := T) (b := b) rfl
      exact this
    rcases of_sort hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [fields_abs] at hf; cases hf; simp [cmpA, cmpT, h, E]
    · rw [fields_pair] at hf; cases hf; simp [cmpA, h]
  one c f tps ts h hf := by
    cases (eq_abs h).1; rw [fields_abs] at hf; cases hf; rfl

theorem fun_has : lookup_fun (funs prog) "has" =
    .Ok (.FunDef "has" ["T"] ["p", "x"] [R T, T] .BooleanType hasBody) := by
  simp [funs, prog, lookup_fun]
theorem fun_same : lookup_fun (funs prog) "same" =
    .Ok (.FunDef "same" ["T"] ["p"] [R T] .BooleanType sameBody) := by
  simp [funs, prog, lookup_fun]
theorem fun_contains : lookup_fun (funs prog) "contains" =
    .Ok (.FunDef "contains" ["T"] ["q", "x"] [Q T, T] .BooleanType containsBody) := by
  simp [funs, prog, lookup_fun]

theorem isRep : IsRep prog "rep" := ⟨"abs", "abs", "Q", R T,
  by simp [sort_equality, lookup_ctor, lookup_sort], by simp [lookup_ctor]⟩

theorem read_isRead : readFn prog "rep" = some "rep" := by
  have h := isRep
  rw [prog] at h ⊢
  simp [readFn, lookup_fun, h]

theorem read_only {f sel : Id} (h : readFn prog f = some sel) : f = "rep" := by
  by_cases e : f = "rep"
  · exact e
  · rw [prog] at h
    simp only [readFn] at h
    split at h <;> try cases h
    next hf =>
    simp only [lookup_fun] at hf
    repeat' split at hf
    all_goals cases hf

/-! ## Evaluation -/

section
variable {O : Oracle} (hO : O.Sound)
include hO

section
variable {Rep' : Id → List Ty → Value → Prop} (hL : Laws O prog Rep') {S : Shape}
include hL

local notation "e≈" => eqB O prog
local notation "Sh" => HasS O prog (fieldShapes prog) Rep' S

/-- What the equivalence gives on pairs of comparable components, from some fuel on. -/
theorem eqv_call (tps : List Ty) {t t' : Ty} {a b c d : Value} (ha : Sh a) (hb : Sh b) (hc : Sh c)
    (hd : Sh d) : Ev (fun n => call O prog false n "eqv" tps [] [pair t a b, pair t' c d])
      (.BoolV (e≈ a c && e≈ b d || e≈ a d && e≈ b c)) := by
  have ev := (cmp_shape hO hL (F := fieldShapes prog) S).ev
  obtain ⟨N, h1⟩ := (ev _ _ ha hc).and (ev _ _ hb hd)
  obtain ⟨M, h2⟩ := (ev _ _ ha hd).and (ev _ _ hb hc)
  refine ⟨max 1 (max N M + 1), fun n hn => ?_⟩
  have h1 := h1 (n - 1) (by omega)
  have h2 := h2 (n - 1) (by omega)
  dsimp only at h1 h2 ⊢
  rw [prog] at h1 h2 ⊢
  simp only [eqvBody, fst, snd] at h1 h2
  rw [call]
  simp only [show ¬ n ≤ 0 by omega, dite_false, lookup_fun, bind_all, dite_true]
  cases e1 : eqB O (.Program _ _ _ _ _ _) a c <;> cases e2 : eqB O (.Program _ _ _ _ _ _) b d <;>
    cases e3 : eqB O (.Program _ _ _ _ _ _) a d <;> cases e4 : eqB O (.Program _ _ _ _ _ _) b c <;>
    simp only [eqvBody, fst, snd] at e1 e2 e3 e4 <;>
    rw [e1, e2] at h1 <;> rw [e3, e4] at h2 <;>
    simp [eqvBody, fst, snd, pair, eval, eval_bool, eval_or, eval_and, lookup_var, env_vars,
      lookup_ctor, select_field, h1, h2]

/-- The equivalence holds of two pairs where their components are equal in one of the two orders. -/
theorem eqv_iff {tps : List Ty} {t t' : Ty} {a b c d : Value} (ha : Sh a) (hb : Sh b) (hc : Sh c)
    (hd : Sh d) : (∃ n, call O prog false n "eqv" tps [] [pair t a b, pair t' c d] =
      .Ok (.BoolV true)) ↔ (e≈ a c && e≈ b d || e≈ a d && e≈ b c) = true := by
  have h := eqv_call hO hL tps (t := t) (t' := t') ha hb hc hd
  constructor
  · rintro ⟨n, hn⟩
    have := h.det (n := n) (fun m hm => call_mono_all hO hm _ _ _ _) hn
    simpa using this.symm
  · intro e; rw [e] at h; exact h.at

end

/-! ## The laws of the equivalence -/

/-- The laws hold on the pairs of values of the shape of a type. -/
theorem laws : Laws O prog (Rep O) := by
  refine laws_of_small fun k hL => ?_
  have sh : ∀ {f tps x}, SmallRep (Rep O) (k + 1) f tps x → ∃ a b, x = pair (arg tps) a b ∧
      HasS O prog (fieldShapes prog) (SmallRep (Rep O) k) (shapeT (arg [arg tps])) a ∧
      HasS O prog (fieldShapes prog) (SmallRep (Rep O) k) (shapeT (arg [arg tps])) b := by
    rintro f tps x ⟨⟨ha, hb⟩, hk⟩
    rename_i a b
    have h1 : sizeOf a < sizeOf (pair (arg tps) a b) := size_adt (by simp)
    have h2 : sizeOf b < sizeOf (pair (arg tps) a b) := size_adt (by simp)
    exact ⟨a, b, rfl, hasS_small ha (by omega), hasS_small hb (by omega)⟩
  have eq := fun S => (cmp_shape hO hL (F := fieldShapes prog) S).equiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c f tps x y h hx hy
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    obtain ⟨c, d, rfl, hc, hd⟩ := sh hy
    obtain ⟨n, hn⟩ := (eqv_call hO hL tps ha hb hc hd).at
    exact ⟨n, _, hn⟩
  · intro c f tps x h hx
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    exact (eqv_iff hO hL ha hb ha hb).2 (by simp [(eq _).refl a ha, (eq _).refl b hb])
  · intro c f tps x y n h hx hy hn
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    obtain ⟨c, d, rfl, hc, hd⟩ := sh hy
    have := (eqv_iff hO hL ha hb hc hd).1 ⟨n, hn⟩
    refine (eqv_iff hO hL hc hd ha hb).2 ?_
    rw [(eq _).symm a c ha hc, (eq _).symm b d hb hd, (eq _).symm a d ha hd,
      (eq _).symm b c hb hc] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
    exact this.imp id And.symm
  · intro c f tps x y z n m h hx hy hz hn hm
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    obtain ⟨c, d, rfl, hc, hd⟩ := sh hy
    obtain ⟨a', b', rfl, ha', hb'⟩ := sh hz
    have h1 := (eqv_iff hO hL ha hb hc hd).1 ⟨n, hn⟩
    have h2 := (eqv_iff hO hL hc hd ha' hb').1 ⟨m, hm⟩
    refine (eqv_iff hO hL ha hb ha' hb').2 ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 h2 ⊢
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [(eq _).eucl a c _ ha hc ha' e1, (eq _).eucl a c _ ha hc hb' e1,
        (eq _).eucl b d _ hb hd ha' e2, (eq _).eucl b d _ hb hd hb' e2]
      exact h2
    · rw [(eq _).eucl a d _ ha hd ha' e1, (eq _).eucl a d _ ha hd hb' e1,
        (eq _).eucl b c _ hb hc ha' e2, (eq _).eucl b c _ hb hc hb' e2]
      exact h2.symm.imp And.symm And.symm

variable {P0 : Program} (hT : O.TypingWF P0)

include hT in
/-- The representations of the values of the quotient's types are pairs of values of the shape. -/
theorem typed_rep {f : Id} {tps : List Ty} {x : Value} (h : TypedRep (CmpArgs E) O prog f tps x) :
    Rep O f tps x := by
  have key : ∀ k f tps x, sizeOf x < k → TypedRep (CmpArgs E) O prog f tps x → Rep O f tps x := by
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      rintro f tps x hk ⟨hc, c, env, s, args, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := eq_abs h1
      have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
      rw [resolveT, erase] at h3
      generalize erase_all (resolveA (env_types env) args) = θ at h3
      cases h3 with
      | prim h => simp [prim_has_type] at h
      | adt _ hf _ he _ =>
        rw [fields_abs] at hf; cases hf
        have h4 := he (x, R (arg tps)) (by simp)
        have c1 : cmpA E true [R (arg tps)] = true :=
          sortsCmp.fields true _ _ _ _ abs_sort rfl hc (.inl rfl) (fields_abs tps)
        have c2 : cmpA E true [arg tps] = true := by
          simpa [cmpA, cmpT, E] using c1
        have c3 := sortsCmp.fields true _ _ _ _ pair_sort rfl c2 (.inl rfl) (fields_pair [arg tps])
        cases h4 with
        | prim h => simp [prim_has_type] at h
        | @adt _ c _ ts vs hs hf hl he _ =>
          rcases of_sort hs with ⟨-, e⟩ | ⟨rfl, -⟩
          · simp at e
          rw [fields_pair] at hf; cases hf
          match vs, hl with
          | [a, b], _ =>
            have ha : sizeOf a < sizeOf (pair (arg tps) a b) := size_adt (by simp)
            have hb : sizeOf b < sizeOf (pair (arg tps) a b) := size_adt (by simp)
            have hk : sizeOf (pair (arg tps) a b) < k + 1 := hk
            have hv : ∀ v, sizeOf v < k → HasE O prog (arg [arg tps]) v →
                HasS O prog (fieldShapes prog) (Rep O) (shapeT (arg [arg tps])) v :=
              fun v hs hv => hasS_of_reps sortsCmp hO (laws hO)
                (fun f tps x h h' => ih f tps x h' h) hv (Nat.le_of_lt hs)
                (cmpT_weak sortsCmp.weak (cmpA_mem c3 _ (by simp)) _)
            exact .pair (hv a (by omega) (he (a, arg [arg tps]) (by simp)))
              (hv b (by omega) (he (b, arg [arg tps]) (by simp)))
  exact key _ _ _ _ (Nat.lt_succ_self _) h

/-- The equivalence holds of equal representations. -/
theorem equal {c f : Id} {tps : List Ty} {x y : Value} (h : sort_equality prog c = some f)
    (hx : Rep O f tps x) (hy : Rep O f tps y) (e : Veq O prog x y true) :
    ∃ n, call O prog false n f tps [] [x, y] = .Ok (.BoolV true) := by
  obtain ⟨-, rfl⟩ := eq_abs h
  cases hx with | @pair _ a b ha hb =>
  cases hy with | @pair _ c d hc hd =>
  refine (eqv_iff hO (laws hO) ha hb hc hd).2 ?_
  have ev := (cmp_shape hO (laws hO) (F := fieldShapes prog) (shapeT (arg [arg tps]))).ev
  obtain ⟨N, hN⟩ := (ev _ _ ha hc).and (ev _ _ hb hd)
  obtain ⟨M, hM⟩ := e
  have h1 := hN (max N M) (by omega)
  have h2 := hM (max N M) (by omega)
  dsimp only at h1 h2
  rw [pair, pair, ve_adt_none hO.toSoundRest pair_eq] at h2
  cases e1 : eqB O prog a c <;> cases e2 : eqB O prog b d <;> rw [e1, e2] at h1 <;>
    simp [hO.values_eq, h1] at h2 ⊢

/-! ## The laws of the members -/

local notation "Rl" => Inox.Quotient.R (D O) O prog (Rep O) (SameTys O)
local notation "RLl" => Inox.Quotient.RL (D O) O prog (Rep O) (SameTys O)

/-- Two representations of one unordered pair. -/
theorem repR_pair {t : Ty} {x y : Value} (ht : arg [t] = t) (h : RepR O prog (Rep O) "eqv" [t] x y) :
    ∃ a b c d, x = pair t a b ∧ y = pair t c d ∧ (∀ v ∈ [a, b, c, d],
      HasS O prog (fieldShapes prog) (Rep O) (shapeT t) v) ∧
      (eqB O prog a c && eqB O prog b d || eqB O prog a d && eqB O prog b c) = true := by
  obtain ⟨hx, hy, h⟩ := h
  cases hx with | @pair _ a b ha hb =>
  cases hy with | @pair _ c d hc hd =>
  have h := (eqv_iff hO (laws hO) ha hb hc hd).1 h
  rw [ht, ht] at ha hb hc hd
  exact ⟨a, b, c, d, by rw [ht], by rw [ht], by simp [ha, hb, hc, hd], h⟩

/-- What `has` gives on a pair, from some fuel on. -/
theorem has_call {t : Ty} {S : Shape} (tps : List Ty) (tys : List TypeBinding) {a b x : Value}
    (ha : HasS O prog (fieldShapes prog) (Rep O) S a)
    (hb : HasS O prog (fieldShapes prog) (Rep O) S b)
    (hx : HasS O prog (fieldShapes prog) (Rep O) S x) :
    Ev (fun n => fcall noGraph O prog n "has" tps tys [pair t a b, x])
      (.BoolV (eqB O prog x a || eqB O prog x b)) := by
  have ev := (cmp_shape hO (laws hO) (F := fieldShapes prog) S).ev
  obtain ⟨N, h1⟩ := (ev _ _ hx ha).and (ev _ _ hx hb)
  refine ⟨max 1 (N + 1), fun n hn => ?_⟩
  have h1 := h1 (n - 1) (by omega)
  dsimp only at h1 ⊢
  rw [prog] at h1 ⊢
  simp only [hasBody, fst, snd] at h1
  rw [fcallA]
  cases e1 : eqB O (.Program _ _ _ _ _ _) x a <;> cases e2 : eqB O (.Program _ _ _ _ _ _) x b <;>
    simp only [hasBody, fst, snd] at e1 e2 <;> rw [e1, e2] at h1 <;>
    simp [show ¬ n ≤ 0 by omega, lookup_fun, bind_all, hasBody, fst, snd, pair, fevalA,
      feval_boolA, feval_orA, lookup_var, env_vars, lookup_ctor, select_field, h1]

/-- What `same` gives on a pair, from some fuel on. -/
theorem same_call {t : Ty} {S : Shape} (tps : List Ty) (tys : List TypeBinding) {a b : Value}
    (ha : HasS O prog (fieldShapes prog) (Rep O) S a)
    (hb : HasS O prog (fieldShapes prog) (Rep O) S b) :
    Ev (fun n => fcall noGraph O prog n "same" tps tys [pair t a b]) (.BoolV (eqB O prog a b)) := by
  obtain ⟨N, h1⟩ := (cmp_shape hO (laws hO) (F := fieldShapes prog) S).ev _ _ ha hb
  refine ⟨max 1 (N + 1), fun n hn => ?_⟩
  have h1 := h1 (n - 1) (by omega)
  dsimp only at h1 ⊢
  rw [prog] at h1 ⊢
  simp only [sameBody, fst, snd] at h1
  rw [fcallA]
  simp [show ¬ n ≤ 0 by omega, lookup_fun, bind_all, sameBody, fst, snd, pair, fevalA,
    lookup_var, env_vars, lookup_ctor, select_field, h1]

/-- What the members give on related arguments, which they have one on whatever the pair. -/
theorem member {f : Id} {Ts : List ST} {U : ST} {n : Int} {tps tps' : List Ty}
    {tys tys' : List TypeBinding} {vs vs' : List Value} {v : Value} (hL : Law f Ts U)
    (hr : RLl Ts vs vs') (h : fcall noGraph O prog n f tps tys vs = .Ok v) :
    ∃ w, Ev (fun m => fcall noGraph O prog m f tps' tys' vs') w ∧ Rl U v w := by
  have eq := fun S => (cmp_shape hO (laws hO) (F := fieldShapes prog) S).equiv
  have mono : ∀ f tps tys vs m, n ≤ m → Le (fcall noGraph O prog n f tps tys vs)
      (fcall noGraph O prog m f tps tys vs) := fun _ _ _ _ _ h => FMono.fcall_mono_all hO h _ _ _ _
  cases hL with
  | has =>
    cases hr with | cons h1 hr =>
    cases hr with | cons h2 hr =>
    cases hr
    obtain ⟨a, b, c, d, rfl, rfl, hs, e⟩ := repR_pair hO arg_int (r_rep.1 h1)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
    obtain ⟨ha, hb, hc, hd⟩ := hs
    obtain ⟨⟨hy, -⟩, -, -⟩ := r_sh.1 h2
    obtain ⟨-, rfl⟩ := (r_base hO).1 h2
    rename_i y
    cases (has_call hO tps tys ha hb hy).det (mono _ _ _ _) h
    refine ⟨_, has_call hO tps' tys' hc hd hy, ?_⟩
    have : ∀ u w, HasS O prog (fieldShapes prog) (Rep O) (shapeT .IntegerType) u →
        HasS O prog (fieldShapes prog) (Rep O) (shapeT .IntegerType) w → eqB O prog u w = true →
          eqB O prog y u = eqB O prog y w := fun u w hu hw e => by
      rw [(eq _).symm _ _ hy hu, (eq _).symm _ _ hy hw]; exact (eq _).eucl _ _ _ hu hw hy e
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [this a c ha hc e1, this b d hb hd e2]; exact r_boolV hO _
    · rw [this a d ha hd e1, this b c hb hc e2, Bool.or_comm]; exact r_boolV hO _
  | same =>
    cases hr with | cons h1 hr =>
    cases hr
    obtain ⟨a, b, c, d, rfl, rfl, hs, e⟩ := repR_pair hO arg_QI (r_rep.1 h1)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
    obtain ⟨ha, hb, hc, hd⟩ := hs
    cases (same_call hO tps tys ha hb).det (mono _ _ _ _) h
    refine ⟨_, same_call hO tps' tys' hc hd, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [(eq _).eucl a c b ha hc hb e1, (eq _).symm c b hc hb, (eq _).eucl b d c hb hd hc e2,
        (eq _).symm d c hd hc]
      exact r_boolV hO _
    · rw [(eq _).eucl a d b ha hd hb e1, (eq _).symm d b hd hb, (eq _).eucl b c d hb hc hd e2]
      exact r_boolV hO _

/-! ## The check of the bodies -/

omit hO in
theorem noInv {tys : List TypeBinding} {c : Id} {tps : List Ty} {T : ST} :
    InvOk (D O) prog tys c tps T := by
  intro k s fs n tparams inv eq _ hs
  simp only [sorts, prog, lookup_sort] at hs
  split at hs
  · cases hs
  · split at hs <;> cases hs

omit hO in
theorem noHolds {c : Id} {θ : List Ty} {xs : List Value} : InvHolds O prog c θ xs := by
  intro k s fs n tparams inv eq _ hs
  simp only [sorts, prog, lookup_sort] at hs
  split at hs
  · cases hs
  · split at hs <;> cases hs

omit hO in
theorem cmpR {t : Ty} (ht : arg [t] = t) (hc : cmpT E true t = true) :
    CmpSort (D O) prog "R" [t] := by
  intro c h
  rcases of_sort h with ⟨-, e⟩ | ⟨rfl, -⟩
  · simp at e
  · exact ⟨pair_eq, [shapeT t, shapeT t], by simp [D, fieldShapes, fields_pair, shapeA, ht],
      by simp [D, fields_pair, stA, ht, stT_cmp (cmpT_weak sortsCmp.weak hc false)]⟩

omit hO in
theorem repSel : RepSel prog "Q" "rep" "eqv" := by
  intro c hc
  rcases of_sort hc with ⟨rfl, -⟩ | ⟨-, e⟩
  · exact ⟨abs_eq, "abs", R T, by simp [ctors, prog, lookup_ctor]⟩
  · simp at e

omit hO in
theorem j_field {t : Ty} (ht : arg [t] = t) (hc : cmpT E true t = true) {tys : List TypeBinding}
    {Γ : List (Id × ST)} {x sel : Id} (hx : look Γ x = some (shR t)) (hs : sel = "a" ∨ sel = "b") :
    J (D O) O prog tys Γ (.ADTSelector (.Variable x) sel) (.sh (shapeT t)) := by
  refine .field (.adtU (.var hx) (cmpR ht hc)) fun c k fs Ts U h hk hF hU => ?_
  rcases of_sort h with ⟨-, e⟩ | ⟨rfl, -⟩
  · simp at e
  simp [ctors, prog, lookup_ctor] at hk
  obtain ⟨-, rfl⟩ := hk
  simp [D, fields_pair, stA, ht, stT_cmp (cmpT_weak sortsCmp.weak hc false)] at hF
  subst hF
  rcases hs with rfl | rfl <;> simp [fieldT] at hU <;> exact hU.symm

omit hO in
theorem zip1 {C : Expr → ST → Prop} {e : Expr} {T : ST} (h : C e T) :
    ∀ p ∈ [e].zip [T], C p.1 p.2 := by
  intro p hp; simp at hp; subst hp; exact h

omit hO in
theorem zip2 {C : Expr → ST → Prop} {e e' : Expr} {T T' : ST} (h : C e T) (h' : C e' T') :
    ∀ p ∈ [e, e'].zip [T, T'], C p.1 p.2 := by
  intro p hp; simp at hp; rcases hp with rfl | rfl
  · exact h
  · exact h'

omit hO in
theorem j_rep {tys : List TypeBinding} {Γ : List (Id × ST)} {e : Expr} {t : Ty} {tps : List Ty}
    (h : J (D O) O prog tys Γ e (shQ t)) :
    J (D O) O prog tys Γ (.FunctionInvocation "rep" tps [e]) (rep t) :=
  .read read_isRead h repSel

/-- The type parameter of a body, passed on. -/
theorem env_param {f : Id} {tys : List TypeBinding} (h : SameTys O tys (tyEnv f)) :
    SameTys O (bind_types ["T"] [T] tys) (tyEnv f) := by
  have e : O.resolve_all tys [T] = O.resolve_all [] [at_ f] := by
    rw [hO.resolve_all tys, hO.resolve_all []]
    have e1 := h T
    rw [hO.resolve (tyEnv f)] at e1
    simp only [tyEnv, lookup_type, dite_true] at e1
    simp only [e1, hO.resolve_all]
  exact sameTys_bind hO (xs := ["T"]) e

/-- The bodies of the functions are checked. -/
theorem j_body {f g : Id} {tys : List TypeBinding} {Ts : List ST} {U : ST} {tparams params : List Id}
    {ptypes : List Ty} {r : Ty} {body : Expr} (h : Body f Ts U) (hs : SameTys O tys (tyEnv f))
    (hf : lookup_fun (funs prog) f = .Ok (.FunDef g tparams params ptypes r body)) :
    Ts.length = params.length ∧ J (D O) O prog tys (params.zip Ts) body U := by
  cases h with
  | has =>
    rw [fun_has] at hf; cases hf
    refine ⟨rfl, .or fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact .eq (.var rfl) (j_field arg_int rfl rfl (.inl rfl))
    · exact .eq (.var rfl) (j_field arg_int rfl rfl (.inr rfl))
  | same =>
    rw [fun_same] at hf; cases hf
    exact ⟨rfl, .eq (j_field arg_QI rfl rfl (.inl rfl)) (j_field arg_QI rfl rfl (.inr rfl))⟩
  | contains =>
    rw [fun_contains] at hf; cases hf
    exact ⟨rfl, .call ⟨_, _, _, _, _, _, fun_has, .inr ⟨.has, env_param hO hs⟩⟩ rfl
      (zip2 (j_rep (.var rfl)) (.var rfl))⟩

omit hO in
theorem inst {f : Id} {θ : List Ty} {g : Id} {tparams params : List Id} {ptypes : List Ty} {r : Ty}
    {body : Expr} (hA : A f = some θ)
    (hf : lookup_fun (funs prog) f = .Ok (.FunDef g tparams params ptypes r body)) :
    bind_types tparams θ [] = tyEnv f := by
  simp only [A] at hA
  split at hA <;> cases hA
  next h =>
  rcases h with rfl | rfl | rfl
  · rw [fun_has] at hf; cases hf; rfl
  · rw [fun_same] at hf; cases hf; rfl
  · rw [fun_contains] at hf; cases hf; rfl

/-- The program satisfies what is asked of its functions and constructors. -/
theorem checked : Checked (D O) O prog (Rep O) (SameTys O) A where
  ok := {
    rept := False.elim
    tag := fun h => h.tag hO _
    bind := fun h => h.bind hO _ _
    body := fun h hf => j_body hO h.1 h.2 hf
    interp := False.elim
    bnd := False.elim
    total := False.elim
    ext := False.elim }
  refl := .refl
  eucl := .eucl
  lawRel := by
    intro f n m tps tys tps' tys' Ts U vs vs' v w g tparams params ptypes r body _ hL _ hr hv hw
    obtain ⟨w', h, r⟩ := member hO (tps' := tps') (tys' := tys') hL.1 hr hv
    cases h.det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hw; exact r
  lawDef := by
    intro f n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body _ hL _ hr hv
    obtain ⟨w', h, _⟩ := member hO (tps' := tps') (tys' := tys') hL.1 hr hv
    obtain ⟨m, hm⟩ := h.at
    exact ⟨m, w', hm⟩
  ctorRel := by
    rintro c θ g Ts xs ys ⟨t, ht, rfl, rfl, rfl, rfl⟩ hr _ _
    cases hr with | cons h1 hr =>
    cases hr with | cons h2 hr =>
    cases hr
    obtain ⟨⟨a1, -⟩, ⟨a2, -⟩, e1⟩ := r_sh.1 h1
    obtain ⟨⟨b1, -⟩, ⟨b2, -⟩, e2⟩ := r_sh.1 h2
    have mk : ∀ {a b}, HasS O prog (fieldShapes prog) (Rep O) (shapeT t) a →
        HasS O prog (fieldShapes prog) (Rep O) (shapeT t) b → Rep O "eqv" [t] (pair t a b) :=
      fun {a b} ha hb => by
        have := Rep.pair (O := O) (θ := [t]) (a := a) (b := b) (by rwa [ht, ht]) (by rwa [ht, ht])
        rwa [ht] at this
    refine ⟨mk a1 b1, mk a2 b2, (eqv_iff hO (laws hO) a1 b1 a2 b2).2 ?_⟩
    rw [eqB_of_veq e1, eqB_of_veq e2]; simp
  ctorDef _ _ _ := noHolds
  inv := by
    rintro c θ g Ts k s fs n tparams i eq _ _ hs
    simp only [sorts, prog, lookup_sort] at hs
    split at hs
    · cases hs
    · split at hs <;> cases hs
  noRead := by
    intro f sel h
    cases read_only h
    exact ⟨by simp [A], fun _ _ _ => ⟨fun h => h.1.ne rfl, fun h => h.1.ne rfl⟩⟩
  answered h := by cases h.1 <;> simp [A]
  inst hA hf := by
    rw [inst hA hf]
    exact ⟨fun h => ⟨h.2, h.1, .refl _⟩, fun h => ⟨h.2, h.1, .refl _⟩⟩

/-- The context of the constraints. -/
def Γ : List (Id × ST) := [("p", shQ .IntegerType), ("s", .sh (.set (.adt "Q" [.IntegerType]))),
  ("u", shQ QI)]

omit hO in
theorem ctx : ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t))))
    = Γ := by
  simp [vars, Γ, resolveT, resolveA, erase, erase_all, stT, E, cmpT, cmpA, shapeT]

theorem tag_int : tag O [] [.IntegerType] = [.IntegerType] := by
  simp [tag, hO.resolve_all, hO.resolve, erase_all, erase]
theorem tag_QI : tag O [] [QI] = [QI] := by
  simp [tag, hO.resolve_all, hO.resolve, erase_all, erase]

omit hO in
/-- A pair built in place, of the type `t`. -/
theorem j_abs {t : Ty} (ht : arg [t] = t) (h : tag O [] [t] = [t]) {a b : Expr}
    (ha : J (D O) O prog [] Γ a (.sh (shapeT t))) (hb : J (D O) O prog [] Γ b (.sh (shapeT t))) :
    J (D O) O prog [] Γ (.ADT "abs" [t] [.ADT "pair" [t] [a, b]]) (shQ t) := by
  have h1 := J.ctorR (D := D O) (O := O) (P := prog) (tys := []) (Γ := Γ) (c := "pair") (tps := [t])
    (es := [a, b]) (g := "eqv") (Ts := [.sh (shapeT t), .sh (shapeT t)])
    ⟨t, ht, rfl, h, rfl, rfl⟩ rfl (zip2 ha hb) noInv
  have h2 := J.abs (tps := [t]) abs_sort abs_eq h1 noInv
  rwa [h] at h2

theorem checks : ∀ q ∈ constraints, ∃ T : ST, T.Truthy ∧ J (D O) O prog []
    ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t))))
      q T := by
  rw [ctx]
  intro q h
  refine ⟨.bool, .inl rfl, ?_⟩
  simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact .call ⟨_, _, _, _, _, _, fun_contains, .inl ⟨.contains, .refl _⟩⟩ rfl
      (zip2 (.var rfl) (.lit rfl))
  · exact .call ⟨_, _, _, _, _, _, fun_same, .inr ⟨.same, .refl _⟩⟩ rfl (zip1 (j_rep (.var rfl)))
  · exact .setMem (.var rfl) (.var rfl)
  · exact .eq (.var rfl) (j_abs arg_QI (tag_QI hO) (.var rfl)
      (j_abs arg_int (tag_int hO) (.lit rfl) (.lit rfl)))

/-- What the solver assumes holds of the program and the constraints, for an oracle that admits
no closures in the program but those of literals. -/
theorem assumption_of {P0 : Program} (hT : O.TypingWF P0)
    (ha : ∀ t v, O.admits prog t v = false) :
    QuotientAssumption (Rep O) O prog (fieldShapes prog) A vars constraints := by
  refine quotientAssumption_of (D := D O) (E := E) (Te := SameTys O) (W := fun _ _ => False)
    hO hT (laws hO) (fun _ _ _ => typed_rep hO hT) (fun c f tps x y => equal hO)
    (discipline_of_admits .refl fun _ T v ts u _ _ h => by rw [ha] at h; cases h)
    (fun h => absurd ⟨"abs", "eqv", abs_eq⟩ h) (fun _ => checked hO) sortsCmp
    (fun _ _ _ _ _ h => h.elim) rfl (fun c θ ts h => by simp [D, h]) (fun _ _ h => h) ?_
    (fun _ h => h.elim) ?_ ?_ (checks hO)
  · intro c θ Ts hf T hm
    simp only [D, Option.map_eq_some_iff] at hf
    obtain ⟨ts, -, rfl⟩ := hf
    exact stA_plain ts T hm
  · intro f θ hA
    simp only [A] at hA
    split at hA <;> cases hA
    next h =>
    rcases h with rfl | rfl | rfl
    · refine ⟨_, _, _, _, _, _, .bool, fun_has, rfl, ?_, ⟨?_, .refl _⟩, .sh _⟩
      · simp [bind_types, resolveA, resolveT, erase_all, erase, okT, cmpT, cmpA, E, lookup_type, at_]
      · simp [bind_types, resolveA, resolveT, erase_all, erase, stA, stT, cmpT, cmpA, E, lookup_type,
          at_, shapeT]
        exact .has
    · refine ⟨_, _, _, _, _, _, .bool, fun_same, rfl, ?_, ⟨?_, .refl _⟩, .sh _⟩
      · simp [bind_types, resolveA, resolveT, erase_all, erase, okT, cmpT, cmpA, E, lookup_type, at_]
      · simp [bind_types, resolveA, resolveT, erase_all, erase, stA, stT, cmpT, cmpA, E, lookup_type,
          at_]
        exact .same
    · refine ⟨_, _, _, _, _, _, .bool, fun_contains, rfl, ?_, ⟨?_, .refl _⟩, .sh _⟩
      · simp [bind_types, resolveA, resolveT, erase_all, erase, okT, cmpT, cmpA, E, lookup_type, at_]
      · simp [bind_types, resolveA, resolveT, erase_all, erase, stA, stT, cmpT, cmpA, E, lookup_type,
          at_, shapeT]
        exact .contains
  · intro t ht
    simp only [vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp [resolveT, resolveA, erase, erase_all, okT, cmpT, cmpA, E]

end

open Classical in
/-- An oracle that admits no closures in the program but those of literals. -/
noncomputable def oracle : Oracle := admitting fun P _ _ => decide (P ≠ prog)

open Classical in
/-- What `quotientAssumption_of` asks can be satisfied by a program with a generic quotient. -/
theorem assumption : QuotientAssumption (Rep oracle) oracle prog (fieldShapes prog) A vars
    constraints := by
  have h0 : ∀ (t : Ty) (v : Value), (fun (P : Program) (_ : Ty) (_ : Value) => decide (P ≠ prog))
      (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) t v = true := by simp [prog]
  exact assumption_of (admitting_sound (fun _ _ _ _ _ => rfl) h0)
    (admitting_typingWF (fun _ _ _ _ _ => rfl) h0) fun _ _ => by
      simp [oracle, admitting_admits]

end Inox.Quotient.Generic
