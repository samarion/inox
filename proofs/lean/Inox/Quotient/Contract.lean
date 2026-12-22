/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEq
import Inox.Quotient.Chosen

/-!
# What the solver assumes of the reads of representations

The solver reads a value of a quotient that isn't constructed in place as the chosen member of its
class, whatever member the program built. Here a program reads a representation through a read
function, whose body is the read `q.rep` of its parameter (`readFn`), and an evaluation where
these reads are of the chosen members is one with a graph (`readGraph`): the calls of the read
functions have the representations of the chosen members as their results, and any other read,
such as that of a value constructed in place, reads the value itself.

`ReadsChosen` assumes that the constraints of a query have the same truth in both evaluations,
where the variables have values of their types. It is about truth, so it says nothing of the
closures and representations that evaluation goes through, which may differ, nor of the fuel. The
congruence of the functions of the program (`Congruent`) isn't enough for it:

- a value may be read after another member of its class was found equal to it, as a key of a map,
  in the middle of a function that gives equal results on equal arguments;
- a function that terminates on each member of a class may do so because it calls itself on
  another member, and does not terminate when it reads the chosen one each time.

`QuotientAssumption` is all that is assumed of a program with quotients, with the laws of the
equivalences. A program without quotients satisfies it (`assumption_of_noEq`), and has the same
evaluations with and without the graph (`readGraph_of_noEq`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The result of the read `v.sel` of a value of a quotient of `P`. -/
def readRep (P : Program) (sel : Id) (v : Value) : Result Value :=
  match P, v with
  | .Program fs cs ss is eqm ft, .ADTV c _ vs =>
    match sort_equality (.Program fs cs ss is eqm ft) c, lookup_ctor cs c with
    | some _, .Ok (.Constructor _ _ fields) => select_field fields vs sel
    | _, _ => .Stuck
  | _, _ => .Stuck

/-- The field `sel` is the representation of a quotient of `P`. -/
def IsRep (P : Program) (sel : Id) : Prop :=
  match P with
  | .Program fs cs ss is eqm ft => ∃ c k s T,
      (sort_equality (.Program fs cs ss is eqm ft) c).isSome ∧
        lookup_ctor cs c = .Ok (.Constructor k s [.Param sel T])

open Classical in
/-- The representation that the function `f` of `P` reads, if it is a read function: its body is
the read of its one parameter. -/
noncomputable def readFn (P : Program) (f : Id) : Option Id :=
  match P with
  | .Program fs cs ss is eqm ft =>
    match lookup_fun fs f with
    | .Ok (.FunDef _ _ [x] _ _ (.ADTSelector (.Variable y) sel)) =>
      if x = y ∧ IsRep (.Program fs cs ss is eqm ft) sel then some sel else none
    | _ => none

/-- The read `sel` of the member `ch v` of the class of `v`, where `v` can be read. -/
def readChosen (P : Program) (ch : Value → Value) (sel : Id) : List Value → Result Value
  | [v] => match readRep P sel v with
    | .Ok _ => readRep P sel (ch v)
    | r => r
  | _ => .Stuck

/-- The graph of the read functions of `P`: they read the members that `ch` chooses. -/
noncomputable def readGraph (P : Program) (ch : Value → Value) : Graph := fun f =>
  (readFn P f).map (readChosen P ch)

/-- The propositions `qs` have the same truth, for values of the types of the variables `vars`,
where the representations are read as those of the members that `ch` chooses. -/
def ReadsChosen (O : Oracle) (P : Program) (ch : Value → Value) (vars : List (Id × Ty))
    (qs : List Expr) : Prop :=
  ∀ vs bs, bind_all (vars.map Prod.fst) vs = .Ok bs →
    List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs (vars.map Prod.snd) →
    ∀ q ∈ qs, ∀ n b, ftruth noGraph O P n (.Env [] bs) q = .Ok b →
      ∃ m, ftruth (readGraph P ch) O P m (.Env [] bs) q = .Ok b

/-- What the solver assumes of a program with quotients and of the constraints `qs` of a query on
the variables `vars`, for the least members of the classes as the chosen ones. -/
structure QuotientAssumption (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (vars : List (Id × Ty)) (qs : List Expr) : Prop where
  /-- The equivalences are equivalences on the representations. -/
  laws : Laws O P (TypedRep O P)
  /-- The equivalences hold of equal representations. -/
  equal : ∀ c f tps x y, sort_equality P c = some f → TypedRep O P f tps x →
    TypedRep O P f tps y → Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true)
  /-- The constraints can't tell the members of a class apart. -/
  reads : ReadsChosen O P (least O P F (TypedRep O P)) vars qs

/-- A program without quotients has no read function. -/
theorem readFn_of_noEq {P : Program} (h : ¬ HasQuotients P) (f : Id) : readFn P f = none := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [readFn]
  split
  · split
    · rename_i hr
      obtain ⟨c, _, _, _, hc, _⟩ := hr.2
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hc
      exact absurd ⟨c, e, he⟩ h
    · rfl
  · rfl

/-- The graph of a program without quotients answers nothing. -/
theorem readGraph_of_noEq {P : Program} (h : ¬ HasQuotients P) (ch : Value → Value) :
    readGraph P ch = noGraph := by
  funext f; simp only [readGraph, readFn_of_noEq h, Option.map_none, noGraph]

/-- A program without quotients satisfies the assumption, whatever the query. -/
theorem assumption_of_noEq {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
    {vars : List (Id × Ty)} {qs : List Expr} (h : ¬ HasQuotients P) :
    QuotientAssumption O P F vars qs where
  laws := laws_of_noEq h
  equal c f _ _ _ hc := absurd ⟨c, f, hc⟩ h
  reads _ _ _ _ _ _ n _ hb := ⟨n, by rw [readGraph_of_noEq h]; exact hb⟩

/-- The laws, and functions that give equal results on equal arguments, make the equivalences hold
of equal representations. -/
theorem assumption_of_laws {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
    {vars : List (Id × Ty)} {qs : List Expr} (hO : O.Sound) (hQ : QuotientLaws O P)
    (hT : ∀ c f tps x y, sort_equality P c = some f → TypedRep O P f tps x →
      TypedRep O P f tps y → TypedArgs O P f tps [] [x, y])
    (hR : ReadsChosen O P (least O P F (TypedRep O P)) vars qs) :
    QuotientAssumption O P F vars qs where
  laws := hQ.laws
  equal _ _ _ _ _ hc hx hy h := equiv_of_sameV hO hQ hT hc hx hy (.eq h)
  reads := hR

/-- Where no solution is one that reads the chosen members, there is no solution. -/
theorem no_solution_of_chosen {O : Oracle} {P : Program}
    {F : Id → List Ty → Option (List Shape)} {vars : List (Id × Ty)} {qs : List Expr}
    (hA : QuotientAssumption O P F vars qs) {vs : List Value} {bs : List Binding}
    (hb : bind_all (vars.map Prod.fst) vs = .Ok bs)
    (hv : List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs (vars.map Prod.snd))
    (h : ¬ ∀ q ∈ qs, ∃ n, ftruth (readGraph P (least O P F (TypedRep O P))) O P n (.Env [] bs) q =
      .Ok true) :
    ¬ ∀ q ∈ qs, ∃ n, ftruth noGraph O P n (.Env [] bs) q = .Ok true := fun hs =>
  h fun q hq => let ⟨n, hn⟩ := hs q hq; hA.reads vs bs hb hv q hq n true hn

/-! ## The read functions, and the chosen members of the lowering -/

section
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {K : Id → Option Id} {ch : Value → Value}
  {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop}

/-- What `readRep` reads of a value of a quotient of one field. -/
theorem readRep_ok {sel : Id} {v x : Value} (h : readRep P sel v = .Ok x) :
    ∃ c f tps vs, v = .ADTV c tps vs ∧ sort_equality P c = some f ∧ x ∈ vs := by
  have mem : ∀ {fs : List Param} {vs : List Value}, select_field fs vs sel = .Ok x → x ∈ vs := by
    intro fs
    induction fs with
    | nil => intro vs h; simp [select_field] at h
    | cons p fs ih =>
      intro vs h
      cases p; cases vs with
      | nil => simp [select_field] at h
      | cons w ws =>
        simp only [select_field] at h
        split at h
        · cases h; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
  cases P with
  | Program fs cs ss is eqm ft =>
  cases v <;> simp only [readRep] at h <;> try cases h
  split at h
  · rename_i hc _; exact ⟨_, _, _, _, rfl, hc, mem h⟩
  · cases h

/-- Two members of a class are read alike through the graph. -/
theorem readChosen_congr (hch : Choice O P F Rep ch) {s : Id} {tps : List Ty} {a b x y : Value}
    {sel : Id} (ha : HasS O P F Rep (.adt s tps) a) (hb : HasS O P F Rep (.adt s tps) b)
    (h : Veq O P a b true) (hx : readRep P sel a = .Ok x) (hy : readRep P sel b = .Ok y) :
    readChosen P ch sel [a] = readChosen P ch sel [b] := by
  simp only [readChosen, hx, hy, hch.eq _ _ _ _ ha hb h]

/-- What the graph answers for a value of a quotient is the representation of the chosen member,
which is the one that the value is lowered with: the read of the lowered value is the lowered
answer, as the representations of a shape are lowered. -/
theorem readChosen_low {a a' x : Value} {sel : Id} (h : readChosen Ps ch sel [a] = .Ok x)
    (l : LowQ Ps K ch RS J a a') : ∃ c' tps' x', a' = .ADTV c' tps' [x'] ∧
      ((∃ f tps T, RS f tps = some T ∧ Lows Ps K (LowQ Ps K ch RS J) x x') ∨
        ((∃ f tps, RS f tps = none) ∧ J x x')) := by
  simp only [readChosen] at h
  split at h
  · obtain ⟨c, f, tps, vs, e, -, hm⟩ := readRep_ok h
    cases l with
    | shape e1 _ _ h1 l1 =>
      rw [e1] at e; cases e; cases List.mem_singleton.1 hm
      exact ⟨_, _, _, rfl, .inl ⟨_, _, _, h1, l1⟩⟩
    | other e1 _ _ h1 l1 =>
      rw [e1] at e; cases e; cases List.mem_singleton.1 hm
      exact ⟨_, _, _, rfl, .inr ⟨⟨_, _, h1⟩, l1⟩⟩
  · rename_i hr; exact (hr x h).elim

/-- A read function reads its argument where no graph answers it: the assumption is about the
graph alone. -/
theorem call_readFn {f sel : Id} {g : Graph} (hg : g f = none) (h : readFn P f = some sel)
    {A : Asm} {n : Int} (hn : 1 < n) {tps : List Ty} {tenv : List TypeBinding} {v x : Value}
    (hx : readRep P sel v = .Ok x) : fcallA A g O P n f tps tenv [v] = .Ok x := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [readFn] at h
  split at h
  · rename_i hf
    split at h
    · rename_i hr
      cases h
      obtain ⟨rfl, -⟩ := hr
      cases v <;> simp only [readRep] at hx <;> try cases hx
      rw [fcallA]
      simp only [show ¬ n ≤ 0 by omega, hg, hf, bind_all, dite_false]
      rw [fevalA, fevalA]
      simp only [env_vars, lookup_var, dite_true]
      split at hx
      · rename_i hc; simp only [hc]; exact hx
      · cases hx
    · cases h
  · cases h

/-- The call of a read function through the graph reads the chosen member. -/
theorem call_readGraph {f sel : Id} (h : readFn P f = some sel) {A : Asm} {n : Int} (hn : 0 < n)
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} :
    fcallA A (readGraph P ch) O P n f tps tenv vs = readChosen P ch sel vs := by
  rw [fcallA]
  simp only [show ¬ n ≤ 0 by omega, readGraph, h, Option.map_some, dite_false]

end

end Inox.Quotient
