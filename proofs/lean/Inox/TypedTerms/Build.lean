/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Clauses
import Inox.TypedTerms.Literals
import Inox.TypedTerms.MapParts
import Inox.TypedTerms.Negation
import Inox.TypedTerms.PredKinds
import Inox.TypedTerms.Query
import Inox.TypedTerms.SetParts
import Inox.Reached.Total
import Inox.Joined.TypeBase
import Inox.Joined.TypingGraphTy

/-!
# The typing of a term from the parts of its value

The query guards the instances of the quantifiers of the input by typings of their terms, which it
may unfold: the typing of an integer `z` by `{x: BigInt | x > 0}` is `z > 0`. `altsClauses` gives
the converse of the clauses of `Inox.TypedTerms.Clauses`: that a term is of a type where its
unfolded typing holds, for the types of the typing symbols of the query.

`build` gives, for a term `z`, a kind `k` and a type `T` of the input, lists of conditions, each of
which has one that holds, unless `z` holds the lowering, of the kind `k`, of a value of `T`
(`RecOk`):

- a value of a primitive type is of it, without conditions, where every value of its type of the
  query is the lowering of one (`leafOk`): not a floating-point number nor a rounding mode, which
  only some bit-vectors are;
- a term that is known to hold a value of the type (`BuildSig.known`) is of it;
- a value of the base of a refinement is of the refinement, unless its predicate doesn't hold:
  one of its negations holds then (`negs_ok`), which `pr` translates as any other predicate;
- a value of a datatype is of a sort of the input, unless one of its fields isn't of the type that
  the sort gives it, for each constructor of the input, where each field is in scope of the types
  of those after it, and likewise the components of tuples and of dependent tuples;
- a type parameter is what it stands for, in its own type environment;
- a set of primitive values is of a type of sets where it is empty, or where the element that Logos
  chooses of it and the others are of the types that they should be, and the empty set, a set of one
  element and a union are where their parts are (`setAlts`);
- a map of primitive keys and values is of a type of maps where it is a constant map of a value that is
  of the type of the values, or one with an entry over a map, where the entry and that map are of their
  types (`mapAlts`);
- a value is of any type, functions too, that a typing symbol of the query says it is of.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-! ## The terms of the fields -/

/-- The constructor and the arguments of an application of a constructor. -/
def spineC : SmtTerm → Option ((native_String × SmtDatatypeDecl × Nat) × List SmtTerm)
  | .DtCons s dd i => some ((s, dd, i), [])
  | .Apply f a => (spineC f).map fun (h, as) => (h, as ++ [a])
  | _ => none

/-- The term of the field `j` of `z`, a value of the constructor `i` of `dd`: the argument of the
constructor where `z` is an application of it, or its selection. -/
def fieldT (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) (z : SmtTerm) (j : Nat) : SmtTerm :=
  match spineC z with
  | some (_, as) => (as[j]?).getD (.Apply (.DtSel s dd i j) z)
  | none => .Apply (.DtSel s dd i j) z

/-- The number of arguments of an application. -/
def nApp : SmtValue → Nat
  | .Apply f _ => nApp f + 1
  | _ => 0

theorem nApp_applyVs : ∀ (as : List SmtValue) (f : SmtValue),
    nApp (applyVs f as) = nApp f + as.length
  | [], _ => rfl
  | a :: as, f => by
    show nApp (applyVs (.Apply f a) as) = _
    rw [nApp_applyVs as (.Apply f a)]
    simp only [nApp, List.length_cons]
    omega

theorem applyVs_cons_inj {s s' : native_String} {dd dd' : SmtDatatypeDecl} {i i' : Nat}
    {as bs : List SmtValue}
    (h : applyVs (.DtCons s dd i) as = applyVs (.DtCons s' dd' i') bs) :
    (s, dd, i) = (s', dd', i') ∧ as = bs := by
  have hl := congrArg nApp h
  simp only [nApp_applyVs, nApp, Nat.zero_add] at hl
  obtain ⟨h1, h2⟩ := applyVs_inj _ _ _ _ hl h
  cases h1
  exact ⟨rfl, h2⟩

theorem spineC_plain {f : SmtTerm} (h : (spineC f).isSome = true) : plainHead f = true := by
  cases f <;> first | rfl | simp [spineC] at h

/-- The value of an application of a constructor is that of the constructor applied to the values
of its arguments, if it is any. -/
theorem spineC_eval (M : SmtModel) : ∀ (z : SmtTerm) {s : native_String} {dd : SmtDatatypeDecl}
    {i : Nat} {as : List SmtTerm}, spineC z = some ((s, dd, i), as) →
    __smtx_model_eval M z = .NotValue ∨
      __smtx_model_eval M z = applyVs (.DtCons s dd i) (as.map (__smtx_model_eval M))
  | .DtCons _ _ _, _, _, _, _, h => by
    simp only [spineC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact .inr rfl
  | .Apply f a, s, dd, i, as, h => by
    simp only [spineC, Option.map_eq_some_iff] at h
    obtain ⟨⟨h0, as0⟩, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [eval_apply_plain M (spineC_plain (by rw [hf]; rfl)) a]
    have ih := spineC_eval M f hf
    rw [List.map_append, List.map_singleton, applyVs_snoc]
    generalize __smtx_model_eval M a = va
    by_cases hva : va = .NotValue
    · subst hva
      left
      cases __smtx_model_eval M f <;> rfl
    rcases ih with ih | ih
    · left; rw [ih]; cases va <;> rfl
    · right
      rw [ih]
      rcases List.eq_nil_or_concat (as0.map (__smtx_model_eval M)) with h0 | ⟨l, x, h0⟩ <;>
        rw [h0]
      · cases va <;> first | rfl | exact absurd rfl hva
      · rw [List.concat_eq_append, applyVs_snoc]
        cases va <;> first | rfl | exact absurd rfl hva

/-- The term of a field has the value of the field. -/
theorem fieldT_eval {M : SmtModel} {z : SmtTerm} {s : native_String} {dd : SmtDatatypeDecl}
    {i j : Nat} {us : List SmtValue} {u : SmtValue}
    (hz : __smtx_model_eval M z = applyVs (.DtCons s dd i) us) (hj : us[j]? = some u)
    (hs : __smtx_model_eval M (.Apply (.DtSel s dd i j) z) = u) :
    __smtx_model_eval M (fieldT s dd i z j) = u := by
  unfold fieldT
  split
  · next h as hsp =>
    obtain ⟨s', dd', i'⟩ := h
    rcases spineC_eval M z hsp with h | h
    · rw [hz] at h
      rcases List.eq_nil_or_concat us with h0 | ⟨l, x, h0⟩ <;> rw [h0] at h
      · cases h
      · rw [List.concat_eq_append, applyVs_snoc] at h; cases h
    · rw [hz] at h
      obtain ⟨-, rfl⟩ := applyVs_cons_inj h
      obtain ⟨a, ha, rfl⟩ := by simpa using hj
      rw [ha]; rfl
  · exact hs

/-! ## The conditions -/

/-- The kind of the values of a type, where they are integers or Booleans, in `n` steps. -/
def tyK : Nat → List TypeBinding → Ty → Option SK
  | _, _, .IntegerType => some .int
  | _, _, .BooleanType => some .bool
  | n + 1, tenv, .RefinementType _ U _ => tyK n tenv U
  | n + 1, tenv, .TypeParameter x => match lookup_type tenv x with
    | some (.TypeBinding _ U uenv) => tyK n uenv U
    | none => none
  | _, _, _ => none

/-- The kinds of the variables of a context that are integers or Booleans. -/
def ctxK (tenv : List TypeBinding) : List CVar → List (Id × SK)
  | [] => []
  | c :: cs => match tyK 32 tenv c.T with
    | some k => (c.x, k) :: ctxK tenv cs
    | none => (ctxK tenv cs).filter fun p => !decide (p.1 = c.x)

/-- The kinds that `VK` takes as `VR`. -/
def vrK : LK → Bool
  | .any | .prim | .int | .bool | .data _ | .code _ | .bv _ _ | .real | .str => true
  | _ => false

mutual
/-- The kind of a variable of a context whose value is known at the kind `k`: `k`, but any value for
the kinds that may have codes of function values, and none for those that do. -/
def boundK : LK → Option LK
  | .data _ | .code _ => some .any
  | .mmap (.prim p) (.prim q) => some (.mmap (.prim p) (.prim q))
  | .fn _ _ | .map _ _ | .mmap _ _ => none
  | .tuple ks => (boundKs ks).map .tuple
  | .tupd c ks => (boundKs ks).map (.tupd c)
  | k => some k
/-- `boundK` of each kind. -/
def boundKs : List LK → Option (List LK)
  | [] => some []
  | k :: ks => match boundK k, boundKs ks with
    | some k', some ks' => some (k' :: ks')
    | _, _ => none
end

mutual
/-- The kinds whose lowerings, where some codes of function values are left out, are lowerings with
all the codes. -/
def monoK : LK → Bool
  | .set (.prim _) | .mset (.prim _) | .map (.prim _) (.prim _) | .mmap (.prim _) (.prim _) => true
  | .fn _ _ | .map _ _ | .mmap _ _ | .set _ | .mset _ => false
  | .tuple ks | .tupd _ ks => monoKs ks
  | _ => true
/-- `monoK` of each kind. -/
def monoKs : List LK → Bool
  | [] => true
  | k :: ks => monoK k && monoKs ks
end

/-- What is known of the applications of the variable `y` of a context to arguments: the conditions
under which one may have no value, the term of the query that holds its value where it has one, and
the kind of the value. -/
abbrev AppWays := List TypeBinding → List CVar → Id → List Expr → List (List SmtTerm × SmtTerm × SK)

/-- What `build` reads: the datatypes of the query, the functions, the constructors and
the sorts of the input, the names of
the constructors that these are lowered to, the functions of the query and its typing symbols, the
functions of the input whose calls have values, the translation of its predicates, and the
applications of function values that the query has. -/
structure BuildSig where
  data : List Data
  funs : List FunDef
  ctors : List Constructor
  sorts : List ADTSort
  names : Id → Option Id
  sigs : List Sig
  tys : List (Id × LK × Ty)
  fk : GFK
  pr : PredTr
  /-- the types whose typing symbols read all the codes of function values (`CodesAtTy`) -/
  allC : Ty → Bool
  /-- the terms that hold values of their types, unless one of their conditions holds (`GHold`) -/
  known : List (List SmtTerm × TRef) := []
  /-- the functions of the query that give the constant map of their argument -/
  consts : Id → Bool := fun _ => false
  /-- the predicates that have a Boolean value where the variables of the context have values of their
  types (`BoolsOk`) -/
  bools : List TypeBinding → List CVar → Expr → Bool := fun _ _ _ => false
  apps : AppWays := fun _ _ _ _ => []

/-- The conditions under which a term may not hold a value of a type, at a kind, in several ways, for
a term whose value is of a type of the query. The flag asks for a value of that type. -/
abbrev Alts := LK → Bool → List TypeBinding → List CVar → SmtTerm → Ty → Ty → List (List SmtTerm)

/-- The most ways that are kept. -/
def altCap : Nat := 8

/-- The variable `x` occurs in the types of the parameters. -/
def occursP (x : Id) (ps : List Param) : Bool :=
  ps.any fun | .Param _ T => (fvT T).contains x

/-- The conditions of the values of the parameters `ps`, of the kinds `ks` and of the types `As` of the
query, whose terms are `sel j`, `sel (j + 1)`, …: each in the scope of those before it that it mentions. -/
def fieldAlts (rec : Alts) (full : Bool) (sel : Nat → SmtTerm) (tenv : List TypeBinding) :
    List CVar → Nat → List LK → List Param → List Ty → List (List SmtTerm)
  | _, _, [], [], [] => [[]]
  | ctx, j, k :: ks, .Param x T :: ps, A :: As =>
    let dep := occursP x ps
    let rest := if dep then match boundK k with
        | some k' => fieldAlts rec full sel tenv (⟨x, k', T, A, sel j⟩ :: ctx) (j + 1) ks ps As
        | none => []
      else fieldAlts rec full sel tenv ctx (j + 1) ks ps As
    ((rec k (full || dep) tenv ctx (sel j) T A).flatMap fun G => rest.map (G ++ ·)).take altCap
  | _, _, _, _, _ => []

/-- The condition that `z` is not of the constructor `(s, dd, i)`, or none where it is an
application of it; nothing where it is one of another. -/
def ctorCond (z : SmtTerm) (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) :
    Option (List SmtTerm) :=
  match spineC z with
  | some (h, _) => if h = (s, dd, i) then some [] else none
  | none => some [.not (.Apply (.DtTester s dd i) z)]

/-- How many selections `z` is under. -/
def selDepth : SmtTerm → Nat
  | .Apply (.DtSel _ _ _ _) t => selDepth t + 1
  | _ => 0

/-- The conditions of a value of the sort `sI` of the input at the type arguments `args`, a sort
without invariant, for each constructor of the datatype `n` of the query, but for terms under more
than two selections, which would not end. -/
def adtAlts (c : BuildSig) (rec : Alts) (full : Bool) (tenv : List TypeBinding) (z : SmtTerm)
    (sI : Id) (args : List Ty) (n : Id) : List (List SmtTerm) :=
  match findData c.data n, lookup_sort c.sorts sI with
  | some d, .Ok (.Sort _ tparams none _) => if 2 < selDepth z then [] else (List.range d.ctors.length).flatMap fun i =>
    match d.ctors[i]?, ctorCond z (nm d.name) d.decl i with
    | some (c', fs'), some cond =>
      match c.ctors.find? fun | .Constructor cn s _ => c.names cn == some c' && s == sI with
      | some (.Constructor cn _ _) => match lookup_ctor c.ctors cn with
        | .Ok (.Constructor _ s1 fields) =>
          if s1 = sI ∧ c.names cn = some c' then
            (fieldAlts rec full (fieldT (nm d.name) d.decl i z) (bind_types tparams args tenv) [] 0
              (List.replicate fields.length .any) fields (fs'.map Prod.snd)).map (cond ++ ·)
          else []
        | _ => []
      | none => []
    | _, _ => []
  | _, _ => []

/-- The conditions that a typing symbol of the type `T`, of a kind that `kOk` accepts, does not hold
of `z`, of one symbol at most. The symbol of a type of function values other than its own erasure also
holds of function values whose typing isn't determined (`Inox.Joined.OpenAt`). -/
def symsFor (kOk : LK → Bool) (c : BuildSig) (tenv : List TypeBinding) (z : SmtTerm) (T A : Ty) :
    List (List SmtTerm) :=
  (c.tys.filterMap fun (g, _) =>
    match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
    | some (_, k, T'), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && tyBeq B A && kOk k && sameClosed tenv T T' &&
            (!Inox.Joined.isFnTy T' || tyEq 100 (erase T') T') then
          some [.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)]
        else none
      | _ => none
    | _, _ => none).take 1

/-- The condition that a typing symbol of the type `T`, of the kind `k`, does not hold of `z`. -/
def symAlts (c : BuildSig) (k : LK) (tenv : List TypeBinding) (z : SmtTerm) (T A : Ty) :
    List (List SmtTerm) :=
  symsFor (fun k' => if vrK k then vrK k' else LK.eqB k' k && monoK k && k.noFn) c tenv z T A

/-- The conditions under which `z` may not be a term of `known` that holds a value of the type `T`,
of the kind `k`. -/
def knownAlts (c : BuildSig) (k : LK) (tenv : List TypeBinding) (z : SmtTerm) (T A : Ty) :
    List (List SmtTerm) :=
  (c.known.filterMap fun (G, r) =>
    if r.z = z ∧ (r.tenv.isEmpty && tyBeq r.A A && (vrK r.k && vrK k || LK.eqB r.k k) &&
        sameClosed tenv T r.T) = true then some G else none).take 2

/-- The condition that a typing symbol of the sets of `U` does not hold of the set `z` of primitive
values of the type `A`. -/
def setSyms (c : BuildSig) (tenv : List TypeBinding) (U A : Ty) (z : SmtTerm) :
    List (List SmtTerm) :=
  if decide (__smtx_typeof z = trT c.data (.SetType A)) then
    symsFor (setKind · A) c tenv z (.SetType U) (.SetType A)
  else []

/-- Each way of `L1` with each of `L2`. -/
def bothAlts (L1 L2 : List (List SmtTerm)) : List (List SmtTerm) :=
  (L1.flatMap fun G => L2.map (G ++ ·)).take altCap

/-- The conditions of a set by its parts, from those `one` of its elements and those `sym` of the
sets that it is made of. -/
def partAlts (T : SmtType) (one sym : SmtTerm → List (List SmtTerm)) :
    SmtTerm → List (List SmtTerm)
  | .set_empty T' => if T' = T then [[]] else []
  | .set_singleton a => one a
  | .set_union a b =>
    bothAlts (sym a ++ partAlts T one sym a) (sym b ++ partAlts T one sym b)
  | _ => []

/-- The conditions under which the value of `a` may not be one of the primitive type `A` of the query
that is of the type `U`. -/
def elemAlts (c : BuildSig) (rec : Alts) (tenv : List TypeBinding) (ctx : List CVar) (U A : Ty)
    (a : SmtTerm) : List (List SmtTerm) :=
  if decide (__smtx_typeof a = trT c.data A) then rec .any true tenv ctx a U A else []

/-- The conditions under which the map `z` of primitive keys and values may not be one of keys of the
type `U` and values of the type `W`: by its default where it is a constant map, and by its last entry
and the map under it. -/
def mapAlts (c : BuildSig) (rec : Alts) (tenv : List TypeBinding) (ctx : List CVar) (z : SmtTerm)
    (U W A B : Ty) : List (List SmtTerm) :=
  if primOn U A && primOn W B then
    match z with
    | .store m k v => if decide (__smtx_typeof m = trT c.data (.MapType A B)) then
        bothAlts (bothAlts (elemAlts c rec tenv ctx U A k) (elemAlts c rec tenv ctx W B v))
          (symsFor (mapKind · A B) c tenv m (.MapType U W) (.MapType A B) ++
            rec .any false tenv ctx m (.MapType U W) (.MapType A B))
      else []
    | .Apply (.UConst g T) a =>
      if (c.sigs.any fun s => c.consts s.name && !s.prop && decide (nm s.name = g) &&
          decide ((s.toDef c.data).ty = T) && match s.params.map Prod.snd with
            | [B'] => tyBeq B' B
            | _ => false) then
        elemAlts c rec tenv ctx W B a
      else []
    | _ => []
  else []

/-- The conditions under which the set `z` of primitive values may not be one of elements of the
type `U`: by its parts, that it is not empty, and those of the element that Logos chooses of it and
of the others. -/
def setAlts (c : BuildSig) (rec : Alts) (tenv : List TypeBinding) (ctx : List CVar) (z : SmtTerm)
    (U A : Ty) : List (List SmtTerm) :=
  if primOn U A then
    let T := trT c.data A
    let one := elemAlts c rec tenv ctx U A
    let ch := SmtTerm.map_diff z (.set_empty T)
    partAlts T one (setSyms c tenv U A) z ++ [[.not (.eq z (.set_empty T))]] ++
      bothAlts (setSyms c tenv U A (.set_minus z (.set_singleton ch))) (one ch)
  else []

/-- Every value of the type `A` of the query is the lowering, of the kind `k`, of a value of the
primitive type `T`. -/
def leafOk (k : LK) (T A : Ty) : Bool :=
  match T, A with
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .StringType, .StringType
  | .RealType, .RealType => vrK k
  | .BVType s w, .BVType s' w' => decide (w = w') && (decide (s = s') && vrK k ||
      s && !s' && match k with
        | .sbv w'' => decide (w'' = w)
        | _ => false)
  | .CharType, .BVType false w => decide (w = 16) && (k matches .char)
  | .UnitType, .TupleType [] => (k matches .unit)
  | _, _ => false

/-- The kinds of the `n` components of a tuple of the kind `k`, for the kinds that `VK` relates by
the components. -/
def compKs (k : LK) (n : Nat) : Option (List LK) :=
  match k with
  | .tuple ks => some ks
  | k => if vrK k then some (List.replicate n .any) else none

mutual
/-- The lowerings of values of the type `A` of the query are of the kind `k`. -/
def anyTo : LK → Ty → Bool
  | .tuple ks, .TupleType As => anyTos ks As
  | .set (.prim p), .SetType A | .mset (.prim p), .SetType A => decide (collPrim A = some p)
  | k, _ => kindLe .any k
/-- `anyTo` of the components of a tuple. -/
def anyTos : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, A :: As => anyTo k A && anyTos ks As
  | _, _ => false
end

/-- The negation of the predicate `p`, where it has a Boolean value. -/
def boolNeg (c : BuildSig) (tenv : List TypeBinding) (ctx : List CVar) (p : Expr) : List SmtTerm :=
  if c.bools tenv ctx p then (c.pr tenv ctx (.Not p)).head?.toList else []

/-- One step of `build`, without the typing symbols of `T` itself. -/
def buildStep (c : BuildSig) (rec : Alts) : Alts := fun k full tenv ctx z T A =>
  if leafOk k T A then [[]] else
  match T, A with
  | .RefinementType y U p, A => match boundK k with
    | some k' =>
      let ctx' := ⟨y, k', U, A, z⟩ :: ctx
      match (negs tenv.isEmpty c.funs c.fk 32 (ctxK tenv ctx') p).bind
          (allSome fun q => ((c.pr tenv ctx' q).head?.map ([·]))) with
      | some ts => (rec k true tenv ctx z U A).map (· ++ ts)
      | none => (boolNeg c tenv ctx' p).flatMap fun t => (rec k true tenv ctx z U A).map (· ++ [t])
    | none => []
  | .TypeParameter x, A => match lookup_type tenv x with
    | some (.TypeBinding _ U uenv) => rec k full uenv [] z U A
    | none => []
  | .TupleType Ts, .TupleType As => match trT c.data (.TupleType As), compKs k Ts.length with
    | .Datatype s dd, some ks =>
      if Ts.all fun T => !(fvT T).contains "" then
        fieldAlts rec full (fieldT s dd 0 z) tenv ctx 0 ks (Ts.map (.Param "")) As
      else []
    | _, _ => []
  | .SigmaType ps U, .TupleType As =>
    match trT c.data (.TupleType As), compKs k (ps.length + 1) with
    | .Datatype s dd, some ks =>
      fieldAlts rec full (fieldT s dd 0 z) tenv ctx 0 ks (ps ++ [.Param "" U]) As
    | _, _ => []
  | .ADTType sI args, .ADTType n [] =>
    if vrK k then adtAlts c rec full tenv z sI args n else []
  | .SetType U, .SetType A =>
    if vrK k || anyTo k (.SetType A) then setAlts c rec tenv ctx z U A else []
  | .MapType U W, .MapType A B =>
    if vrK k || mapKind k A B then mapAlts c rec tenv ctx z U W A B else []
  | _, _ => []

/-- The conditions under which `z`, a value of the type `A` of the query, may not hold a value of
the type `T` of the input, of the kind `k`, where the variables of `ctx` have the values of their
terms, to the depth `n`: in several ways, each with a condition that holds then. -/
def build (c : BuildSig) : Nat → Alts
  | 0 => fun _ _ _ _ _ _ _ => []
  | n + 1 => fun k full tenv ctx z T A =>
    knownAlts c k tenv z T A ++ ((if full then [] else symAlts c k tenv z T A) ++
      buildStep c (build c n) k full tenv ctx z T A)

mutual
/-- No real nor function value is in the type (`Inox.Bridge.NoReal`). -/
def noRealT : Ty → Bool
  | .RealType | .FunctionType _ _ => false
  | .SetType A => noRealT A
  | .MapType A B => noRealT A && noRealT B
  | .TupleType Ts => noRealTs Ts
  | _ => true
/-- `noRealT` of each type. -/
def noRealTs : List Ty → Bool
  | [] => true
  | T :: Ts => noRealT T && noRealTs Ts
end

mutual
theorem noRealT_sound : ∀ {T : Ty}, noRealT T = true → NoReal T
  | .SetType A, h => by simp only [noRealT] at h; simpa only [NoReal] using noRealT_sound h
  | .MapType A B, h => by
    simp only [noRealT, Bool.and_eq_true] at h
    simpa only [NoReal] using ⟨noRealT_sound h.1, noRealT_sound h.2⟩
  | .TupleType Ts, h => by simp only [noRealT] at h; simpa only [NoReal] using noRealTs_sound h
  | .RealType, h | .FunctionType _ _, h => by simp [noRealT] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .ADTType _ _, _ | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp [NoReal]
theorem noRealTs_sound : ∀ {Ts : List Ty}, noRealTs Ts = true → NoReals Ts
  | [], _ => by simp [NoReals]
  | T :: Ts, h => by
    simp only [noRealTs, Bool.and_eq_true] at h
    simpa only [NoReals] using ⟨noRealT_sound h.1, noRealTs_sound h.2⟩
end

/-- No real nor function value is among the fields of the datatypes `D`. -/
def realFreeT (D : List Data) : Bool :=
  D.all fun d => d.ctors.all fun c => c.2.all fun f => noRealT f.2

/-- The conditions under which `z` may not hold a value of the type `B` of the query: none where its
value is one of `B` as it is of its type, and those of the terms of `known` otherwise, as a real of a
model needs not be a fraction. -/
def atAlts (c : BuildSig) (z : SmtTerm) (B : Ty) : List (List SmtTerm) :=
  if realFreeT c.data && noRealT B then [[]] else
  (c.known.filterMap fun (G, r) => if r.z = z ∧ tyBeq r.A B = true then some G else none).take 2

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols, each from
the conditions that `alts` gives, at any kind where every lowering is of the kind of the symbol, and at
that kind otherwise. A condition on literals that never holds is left out: the clause for
`1` and the integers above zero is its typing, without `(not (> 1 0))`. -/
def altsClauses (c : BuildSig) (alts : Alts) (ks : List SmtTerm) : List SmtTerm :=
  (c.tys.map (·.1)).eraseDups.flatMap fun g =>
    match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
    | some (_, k, T), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && c.allC T then
          let k' := if anyTo k B then .any else k
          ks.flatMap fun z =>
            if decide (__smtx_typeof z = trT c.data B) && decide (__smtx_typeof z ≠ .None) then
              (bothAlts (atAlts c z B) (alts k' (!kindLe .any k) [] [] z T B)).filterMap fun L =>
                let t := orAll (L.filter (!refuted ·)) (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
                if __smtx_typeof t = .Bool then some t else none
            else []
        else []
      | _ => []
    | _, _ => []

/-! ## They are sound -/

theorem realFreeT_of {D : List Data} (h : realFreeT D = true) : RealFree D := by
  intro d hd c hc f hf
  simp only [realFreeT, List.all_eq_true] at h
  exact noRealT_sound (h d hd c hc f hf)


theorem lookup_filter_ne {x y : Id} (h : y ≠ x) : ∀ l : List (Id × SK),
    (l.filter fun p => !decide (p.1 = x)).lookup y = l.lookup y
  | [] => rfl
  | (z, k) :: l => by
    by_cases hz : z = x
    · subst hz
      simp only [List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.lookup_cons, beq_false_of_ne h]
      exact lookup_filter_ne h l
    · simp only [List.filter_cons, hz, decide_false, Bool.not_false, ↓reduceIte, List.lookup_cons]
      rw [lookup_filter_ne h l]

theorem lookup_filter_self {x : Id} : ∀ l : List (Id × SK),
    (l.filter fun p => !decide (p.1 = x)).lookup x = none
  | [] => rfl
  | (z, k) :: l => by
    by_cases hz : z = x
    · simp only [List.filter_cons, hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact lookup_filter_self l
    · simp only [List.filter_cons, hz, decide_false, Bool.not_false, ↓reduceIte, List.lookup_cons,
        beq_false_of_ne (Ne.symm hz)]
      exact lookup_filter_self l

theorem occursP_false {x y : Id} {T : Ty} {ps : List Param} (h : occursP x ps = false)
    (hp : Param.Param y T ∈ ps) : x ∉ fvT T := by
  intro hx
  have : occursP x ps = true := List.any_eq_true.mpr ⟨_, hp, by simpa using hx⟩
  rw [h] at this; cases this

section Sound
variable [FunTyping] [FunCodes] {c : BuildSig} {O : Oracle}
  {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {C : Codes}
  {CT : DCodes} {M : SmtModel}

/-- The value of `z` is one of the type `A` of the query. -/
def AtTy (D : List Data) (M : SmtModel) (z : SmtTerm) (A : Ty) : Prop :=
  ∃ w, HasV D w A ∧ __smtx_model_eval M z = trV D w

/-- `z` holds the lowering, of the kind `k`, of a value of the type `T` of the input, which is of the
type `A` of the query where `full` says so. -/
def Got (D : List Data) (O : Oracle) (P : Program) (K : Id → Option Id) (C : Codes) (M : SmtModel)
    (k : LK) (full : Bool) (E : Env) (z : SmtTerm) (T A : Ty) : Prop :=
  ∃ v w, __smtx_model_eval M z = trV D w ∧ (full = true → HasV D w A) ∧
    O.has_type P E v T = true ∧ VK K C k v w

/-- The predicates that `bools` accepts have a Boolean value, where the variables of the context have
values of their types. -/
def BoolsOk (D : List Data) (O : Oracle) (P : Program) (K : Id → Option Id) (C : Codes) (CT : DCodes)
    (M : SmtModel) (bools : List TypeBinding → List CVar → Expr → Bool) : Prop :=
  ∀ tenv ctx bs p, bools tenv ctx p = true → CtxOk D O P K C CT M tenv ctx bs →
    ∃ b, Evs O P (.Env tenv bs) p (.BoolV b)

/-- One of the conditions holds, or the term holds a value of the type. -/
def RecOk (D : List Data) (O : Oracle) (P : Program) (K : Id → Option Id) (C : Codes) (CT : DCodes)
    (M : SmtModel) (rec : Alts) : Prop :=
  ∀ k full tenv ctx bs z T A G, CtxOk D O P K C CT M tenv ctx bs → AtTy D M z A →
    G ∈ rec k full tenv ctx z T A →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ Got D O P K C M k full (.Env tenv bs) z T A

theorem vrK_iff {K : Id → Option Id} {k : LK} (h : vrK k = true) {v w : Value} :
    VK K C k v w ↔ VR K C v w := by
  cases k <;> first | exact Iff.rfl | simp [vrK] at h

/-- A primitive value has no codes. -/
theorem df_primK {p : PK} {v w : Value} : DF CT (EK.prim p).lk v w := by
  cases p <;> (refine .other ?_ ?_ ?_ <;> simp [EK.lk])

/-- A map of primitive keys and values is lowered to the same whatever the codes. -/
theorem mmap_prim_ok {K : Id → Option Id} {C1 C2 : Codes} {p q : PK} {v w : Value}
    (h : VK K C1 (.mmap (.prim p) (.prim q)) v w) : VK K C2 (.mmap (.prim p) (.prim q)) v w CT := by
  cases v <;> cases w <;> try exact (h : False).elim
  obtain ⟨hd, ys, hsub, hst, hes, -⟩ := h
  exact ⟨hd, ys, hsub, fun k => ⟨⟨(hst k).1.1, .inr fun _ _ => df_primK⟩, (hst k).2⟩, hes,
    .inr ⟨pwE_mono (fun _ _ _ => trivial) (fun _ _ _ => df_primK) hes, df_primK⟩⟩

mutual
theorem boundK_ok {K : Id → Option Id} : ∀ {k k' : LK} {v w : Value}, boundK k = some k' →
    VK K C k v w → VK K C k' v w ∧ VK K C k' v w CT
  | .tuple ks, _, v, w, h, hv => by
    simp only [boundK, Option.map_eq_some_iff] at h
    obtain ⟨ks', h, rfl⟩ := h
    cases v <;> cases w <;> first | exact (hv : False).elim | exact boundKs_ok h hv
  | .tupd _ ks, _, v, w, h, hv => by
    simp only [boundK, Option.map_eq_some_iff] at h
    obtain ⟨ks', h, rfl⟩ := h
    cases v <;> cases w <;> first
      | exact (hv : False).elim
      | exact ⟨⟨hv.1, (boundKs_ok h hv.2).1⟩, hv.1, (boundKs_ok h hv.2).2⟩
  | .mmap a b, _, v, w, h, hv => by
    cases a <;> cases b <;> simp only [boundK, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact ⟨hv, mmap_prim_ok hv⟩
  | .set _, _, v, w, h, hv | .mset _, _, v, w, h, hv => by
    simp only [boundK, Option.some.injEq] at h
    subst h
    cases v <;> cases w <;> exact ⟨hv, hv⟩
  | .fn _ _, _, _, _, h, _ | .map _ _, _, _, _, h, _ => by
    simp [boundK] at h
  | .data _, _, _, _, h, hv | .code _, _, _, _, h, hv | .int, _, _, _, h, hv | .prim, _, _, _, h, hv
  | .any, _, _, _, h, hv | .wrap _, _, _, _, h, hv | .bool, _, _, _, h, hv
  | .bv _ _, _, _, _, h, hv | .real, _, _, _, h, hv | .char, _, _, _, h, hv | .unit, _, _, _, h, hv
  | .sbv _, _, _, _, h, hv | .fp _ _, _, _, _, h, hv | .rm, _, _, _, h, hv
  | .str, _, _, _, h, hv => by
    simp only [boundK, Option.some.injEq] at h
    subst h
    exact ⟨hv, hv⟩
theorem boundKs_ok {K : Id → Option Id} : ∀ {ks ks' : List LK} {vs ws : List Value},
    boundKs ks = some ks' → VKs K C ks vs ws → VKs K C ks' vs ws ∧ VKs K C ks' vs ws CT
  | [], _, [], [], h, _ => by simp only [boundKs, Option.some.injEq] at h; subst h; exact ⟨trivial, trivial⟩
  | k :: ks, _, v :: vs, w :: ws, h, hv => by
    simp only [boundKs] at h
    split at h
    · next k' ks' h1 h2 =>
      cases h
      have a := boundK_ok h1 hv.1
      have b := boundKs_ok h2 hv.2
      exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩
    · cases h
  | [], _, _ :: _, _, _, h | [], _, [], _ :: _, _, h | _ :: _, _, [], _, _, h
  | _ :: _, _, _ :: _, [], _, h => (h : False).elim
end

mutual
theorem monoK_ok {K : Id → Option Id} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {k : LK} {v w : Value}, monoK k = true → VK K C1 k v w → VK K C2 k v w
  | .tuple ks, v, w, h, hv => by
    cases v <;> cases w <;> first | exact (hv : False).elim | exact monoKs_ok hle h hv
  | .tupd _ ks, v, w, h, hv => by
    cases v <;> cases w <;> first | exact (hv : False).elim | exact ⟨hv.1, monoKs_ok hle h hv.2⟩
  | .set e, v, w, h, hv | .mset e, v, w, h, hv => by
    cases e <;> simp only [monoK, Bool.false_eq_true] at h
    cases v <;> cases w <;> exact hv
  | .mmap a b, _, _, h, hv => by
    cases a <;> cases b <;> simp only [monoK, Bool.false_eq_true] at h
    exact mmap_prim_ok hv
  | .map a b, v, w, h, hv => by
    cases a <;> cases b <;> simp only [monoK, Bool.false_eq_true] at h
    cases v <;> cases w <;> exact hv
  | .fn _ _, _, _, h, _ => by simp [monoK] at h
  | .data _, _, _, _, hv | .code _, _, _, _, hv | .int, _, _, _, hv | .prim, _, _, _, hv
  | .any, _, _, _, hv | .bool, _, _, _, hv | .bv _ _, _, _, _, hv | .real, _, _, _, hv
  | .str, _, _, _, hv => (vrK_iff rfl).mpr (vr_mono hle ((vrK_iff rfl).mp hv))
  | .wrap _, _, _, _, hv | .char, _, _, _, hv | .unit, _, _, _, hv | .sbv _, _, _, _, hv
  | .fp _ _, _, _, _, hv | .rm, _, _, _, hv => hv
theorem monoKs_ok {K : Id → Option Id} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {ks : List LK} {vs ws : List Value}, monoKs ks = true → VKs K C1 ks vs ws → VKs K C2 ks vs ws
  | [], [], [], _, _ => trivial
  | k :: ks, _ :: _, _ :: _, h, hv => by
    simp only [monoKs, Bool.and_eq_true] at h
    exact ⟨monoK_ok hle h.1 hv.1, monoKs_ok hle h.2 hv.2⟩
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => (h : False).elim
end

theorem vks_vrs_any {K : Id → Option Id} : ∀ {n : Nat} {vs ws : List Value},
    VKs K C (List.replicate n .any) vs ws → VRs K C vs ws
  | 0, [], [], _ => .nil
  | n + 1, _ :: _, _ :: _, h => .cons h.1 (vks_vrs_any (n := n) h.2)
  | 0, _ :: _, _, h | 0, [], _ :: _, h | _ + 1, [], _, h | _ + 1, _ :: _, [], h => (h : False).elim

/-- A tuple whose components are of the kinds `compKs` is of the kind of the tuple. -/
theorem compKs_ok {K : Id → Option Id} {k : LK} {n : Nat} {ks : List LK} {vs ws : List Value}
    (h : compKs k n = some ks) (hv : VKs K C ks vs ws) : VK K C k (.TupleV vs) (.TupleV ws) := by
  unfold compKs at h
  split at h
  · cases h; exact hv
  · split at h
    · next hk => cases h; exact (vrK_iff hk).mpr (.tuple (vks_vrs_any hv))
    · cases h

theorem trV_tuple_congr {D : List Data} {ws ws' : List Value}
    (h : ws'.map (trV D) = ws.map (trV D)) : trV D (.TupleV ws') = trV D (.TupleV ws) := by
  simp only [trV, trVl_eq, trVs_eq, h]

/-- The components of a tuple of the query, as terms, have their values. -/
theorem tuple_fields {D : List Data} (hD : DataOk D) {z : SmtTerm} {ws : List Value}
    {As : List Ty} {s : native_String} {dd : SmtDatatypeDecl}
    (he : __smtx_model_eval M z = trV D (.TupleV ws)) (hA : HasV D (.TupleV ws) (.TupleType As))
    (hT : trT D (.TupleType As) = .Datatype s dd) (i : Nat) (w : Value) (hi : ws[i]? = some w) :
    __smtx_model_eval M (fieldT s dd 0 z (0 + i)) = trV D w := by
  obtain ⟨_, he', hvs⟩ := hasV_tuple hA
  cases he'
  obtain ⟨-, d, hf, -, -, hT'⟩ := fragTy_tuple (hasV_fragTy hA)
  have hT2 := hT
  rw [hT'] at hT2
  cases hT2
  rw [Nat.zero_add]
  exact fieldT_eval (by rw [he, trV_tuple hD hf hvs]) (by simp [hi]) (eval_tupSel hD he hA hT hi)

theorem vks_of_anyTos {D : List Data} {K : Id → Option Id} : ∀ {ks : List LK} {As : List Ty}
    {vs ws : List Value}, (∀ k ∈ ks, ∀ A v w, HasV D w A → anyTo k A = true → VR K C v w →
      VK K C k v w) → anyTos ks As = true → List.Forall₂ (HasV D) ws As → VRs K C vs ws →
      VKs K C ks vs ws
  | [], [], _, _, _, _, .nil, .nil => trivial
  | k :: ks, A :: As, _, _, h, ha, .cons hw hws, .cons hr hrs => by
    simp only [anyTos, Bool.and_eq_true] at ha
    exact ⟨h k List.mem_cons_self _ _ _ hw ha.1 hr,
      vks_of_anyTos (fun k hk => h k (List.mem_cons_of_mem _ hk)) ha.2 hws hrs⟩
  | [], _ :: _, _, _, _, ha, _, _ | _ :: _, [], _, _, _, ha, _, _ => by simp [anyTos] at ha

/-- A lowering is one of each kind that `anyTo` accepts for its type. -/
theorem vk_of_anyTo {D : List Data} {K : Id → Option Id} (k : LK) (A : Ty) (v w : Value)
    (hw : HasV D w A) (ha : anyTo k A = true) (hr : VR K C v w) : VK K C k v w := by
  by_cases hk : kindLe .any k = true
  · exact kindLe_sound (k := .any) hk hr
  cases k with
  | tuple ks =>
    cases A with
    | TupleType As =>
      simp only [anyTo] at ha
      obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
      cases hr with
      | prim h => simp [Inox.Encoded.IsPrim] at h
      | tuple hs => exact vks_of_anyTos (fun k hk A v w => vk_of_anyTo k A v w) ha hvs hs
    | _ => exact absurd ha hk
  | set e =>
    cases e with
    | prim p =>
      cases A with
      | SetType A =>
        simp only [anyTo, decide_eq_true_eq] at ha
        obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set hw
        cases hr with
        | prim h => simp [Inox.Encoded.IsPrim] at h
        | set _ _ =>
          simp only [VK]
          exact pw_self fun x hx => ⟨ofV_collPrim ha (hxs x hx), rfl⟩
      | _ => exact absurd ha hk
    | _ => exact absurd ha hk
  | mset e =>
    cases e with
    | prim p =>
      cases A with
      | SetType A =>
        simp only [anyTo, decide_eq_true_eq] at ha
        obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set hw
        cases hr with
        | prim h => simp [Inox.Encoded.IsPrim] at h
        | set _ _ =>
          simp only [VK, MS]
          exact pw_pm (pw_self fun x hx => ⟨ofV_collPrim ha (hxs x hx), rfl⟩)
      | _ => exact absurd ha hk
    | _ => exact absurd ha hk
  | _ => exact absurd ha hk
termination_by sizeOf k
decreasing_by
  have := List.sizeOf_lt_of_mem hk
  subst_vars
  simp_wf
  omega

omit [FunTyping] [FunCodes] in
theorem bothAlts_mem {L1 L2 : List (List SmtTerm)} {G : List SmtTerm} (h : G ∈ bothAlts L1 L2) :
    ∃ G1 ∈ L1, ∃ G2 ∈ L2, G = G1 ++ G2 := by
  obtain ⟨G1, h1, h⟩ := List.mem_flatMap.mp (List.mem_of_mem_take h)
  obtain ⟨G2, h2, rfl⟩ := List.mem_map.mp h
  exact ⟨G1, h1, G2, h2, rfl⟩

open Classical in
/-- The clauses of conditions that are sound hold in the models where the typing symbols of the query
are those of its types. -/
theorem altsClauses_sound (hty : LogosTyping) (hwf : model_wf M)
    (hS : SigOk c.data c.sigs) {alts : Alts} (halts : RecOk c.data O P c.names C CT M alts)
    (hknown : GHold c.data O P c.names C CT M c.known)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hallC : ∀ T, c.allC T = true → CF T = C)
    (hcalls : CallsOk G O Pq c.data c.sigs 2 M) (ks : List SmtTerm) :
    ∀ t ∈ altsClauses c alts ks, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  obtain ⟨g, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next g1 k T s hf hs =>
  split at ht
  swap
  · cases ht
  next B hB =>
  split at ht
  swap
  · cases ht
  next hok =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hprop, hall⟩ := hok
  obtain ⟨z, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next hzt =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hzt
  obtain ⟨L, hL, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next hb =>
  cases ht
  have hsS := List.mem_of_find?_eq_some hs
  have hname : s.name = g := by simpa using List.find?_some hs
  have hBf : FragTy c.data B := by
    have : B ∈ s.params.map Prod.snd := by rw [hB]; exact List.mem_cons_self
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    exact hS.params s hsS p hp
  refine orAll_true hty hwf hb (Or.imp_left holds_not_refuted ?_)
  obtain ⟨G1, h1, G2, h2, rfl⟩ := bothAlts_mem hL
  have hat : (∃ g ∈ G1, __smtx_model_eval M g = .Boolean true) ∨ AtTy c.data M z B := by
    unfold atAlts at h1
    split at h1
    · next hR =>
      simp only [Bool.and_eq_true] at hR
      have hT := hty.1 M z hwf hzt.2
      rw [hzt.1] at hT
      exact .inr (typed_inv1 hS.data (realFreeT_of hR.1) hBf (noRealT_sound hR.2) hT.1 hT.2)
    · obtain ⟨⟨G, r⟩, hr, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take h1)
      simp only at h
      split at h
      · next hc =>
        cases h
        refine (hknown _ _ hr).imp_right fun ⟨_, _, _, w, he, hw, _⟩ => ⟨w, ?_, hc.1 ▸ he⟩
        exact tyBeq_eq _ _ hc.2 ▸ hw
      · cases h
  rcases hat with ⟨g, hg, h⟩ | hat
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  obtain ⟨w, hw, he⟩ := hat
  rcases halts _ _ [] [] [] z T B G2 trivial ⟨w, hw, he⟩ h2 with
    ⟨g, hg, h⟩ | ⟨v, w', he', hf', hT', hr⟩
  · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
  refine .inr ?_
  have hGg := hG _ _ _ _ hf
  rw [← hname, hallC T hall] at hGg
  have hVK : VK c.names C k v w' := by
    split at hr
    swap
    · exact hr
    next hk =>
    by_cases hk1 : kindLe .any k = true
    · exact kindLe_sound (k := .any) hk1 hr
    · exact vk_of_anyTo k B v w' (hf' (by simpa using hk1)) hk hr
  have hcall : fcall G O Pq 2 s.name [] [] [w] = .Ok (.BoolV true) := by
    rw [fcall_graph hGg (by decide)]
    unfold typingGS
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_true
      (show ∃ v', trV c.data v' = trV c.data w ∧
        (TypingAt O _ c.names C (.Env [] []) k T v' ∨ OpenAt O _ c.names C (.Env [] []) k T v')
        from ⟨w', he'.symm.trans he, .inl (typingAt_of ⟨v, hT', hVK⟩)⟩))
  have happ := hcalls.1 s hsS hprop [] [w] _ (by rw [hB]; exact .cons hw .nil) hcall
  rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
      = spine (.UConst (nm s.name) (s.toDef c.data).ty) [z] from rfl,
    eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, he]
  simp only [List.map_cons, List.map_nil] at happ
  rw [happ]
  rfl

section
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

theorem tyK_has {P : Program} {v : Value} : ∀ {n : Nat} {tenv : List TypeBinding} {T : Ty} {k : SK}
    {bs : List Binding}, tyK n tenv T = some k → O.has_type P (.Env tenv bs) v T = true → k.has v := by
  intro n
  induction n with
  | zero =>
    intro tenv T k bs h hv
    cases T <;> simp only [tyK, Option.some.injEq, reduceCtorEq] at h <;> subst h
    all_goals
      have := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at this
      exact ⟨_, rfl⟩
  | succ n ih =>
    intro tenv T k bs h hv
    cases T <;> simp only [tyK, Option.some.injEq, reduceCtorEq] at h
    case RefinementType x U p => exact ih h ((has_type_ref hO hTW).mp hv).1
    case TypeParameter x =>
      split at h
      · next hl => exact ih h ((has_type_tparam_bound hO hTW (env := .Env _ _) hl).mp hv)
      · cases h
    all_goals
      subst h
      have := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at this
      exact ⟨_, rfl⟩

/-- The variables of a context have values of their kinds. -/
theorem ctxK_ok {D : List Data} {P : Program} {K : Id → Option Id} {tenv : List TypeBinding} :
    ∀ {ctx : List CVar} {bs : List Binding}, CtxOk D O P K C CT M tenv ctx bs →
      EnvK (ctxK tenv ctx) (.Env tenv bs)
  | [], [], _ => fun x k h => by simp [ctxK] at h
  | [], _ :: _, h | _ :: _, [], h => by simp [CtxOk] at h
  | u :: ctx, .Binding x v :: bs, ⟨hx, ⟨_, _, _, hT, _⟩, hr⟩ => by
    subst hx
    have ih := ctxK_ok hr
    unfold ctxK
    split
    · next k hk => exact envK_bind ih (tyK_has hO hTW hk hT.1)
    · intro y k hy
      by_cases hyx : y = u.x
      · subst hyx; rw [lookup_filter_self] at hy; cases hy
      · rw [lookup_filter_ne hyx] at hy
        simpa [env_vars, lookup_var, hyx] using ih y k hy


/-- The conditions of the values of parameters: one holds, or the values are of the types of the
parameters, each where those before it are bound. -/
theorem fieldAlts_ok {D : List Data} {P : Program} {K : Id → Option Id} {rec : Alts}
    (hrec : RecOk D O P K C CT M rec) {full : Bool} {sel : Nat → SmtTerm}
    {tenv : List TypeBinding} : ∀ {ks : List LK} {ps : List Param} {As : List Ty} {ctx : List CVar}
    {bs bs' : List Binding} {j : Nat} {ws : List Value} {G : List SmtTerm},
    CtxOk D O P K C CT M tenv ctx bs →
    (∀ x T, Param.Param x T ∈ ps → ∀ z ∈ fvT T, lookup_var bs z = lookup_var bs' z) →
    List.Forall₂ (HasV D) ws As →
    (∀ i w, ws[i]? = some w → __smtx_model_eval M (sel (j + i)) = trV D w) →
    G ∈ fieldAlts rec full sel tenv ctx j ks ps As →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ vs ws', ParamsTyped O P (.Env tenv bs') vs ps ∧ VKs K C ks vs ws' ∧
        ws'.map (trV D) = ws.map (trV D) ∧ (full = true → List.Forall₂ (HasV D) ws' As)
  | [], [], [], _, _, _, _, ws, _, _, _, hw, _, _ => by
    cases hw
    exact .inr ⟨[], [], trivial, trivial, rfl, fun _ => .nil⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | _ :: _, .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | k :: ks, .Param x T :: ps, A :: As, ctx, bs, bs', j, _, G, hc, hfv, .cons (a := w) (l₁ := ws) hw hws, hs, hG => by
    simp only [fieldAlts] at hG
    obtain ⟨G1, hG1, hG⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hG)
    obtain ⟨G2, hG2, rfl⟩ := List.mem_map.mp hG
    have h0 : __smtx_model_eval M (sel j) = trV D w := hs 0 w rfl
    have hs' : ∀ i w', ws[i]? = some w' → __smtx_model_eval M (sel (j + 1 + i)) = trV D w' := by
      intro i w' hi
      have := hs (i + 1) w' (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    rcases hrec _ _ _ _ _ _ _ _ _ hc ⟨w, hw, h0⟩ hG1 with ⟨g, hg, hgt⟩ | ⟨v, w', he, hf, ht, hr⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    have ht' : O.has_type P (.Env tenv bs') v T = true := by
      rw [← has_type_agree hTW (hfv x T List.mem_cons_self)]; exact ht
    have hrest : (∃ g ∈ G2, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws', ParamsTyped O P (.Env tenv (.Binding x v :: bs')) vs ps ∧ VKs K C ks vs ws' ∧
          ws'.map (trV D) = ws.map (trV D) ∧ (full = true → List.Forall₂ (HasV D) ws' As) := by
      cases hd : occursP x ps with
      | true =>
        simp only [hd, ↓reduceIte] at hG2
        split at hG2
        swap
        · cases hG2
        next k' hk' =>
        have hr' := boundK_ok (CT := CT) hk' hr
        refine fieldAlts_ok hrec (ctx := ⟨x, k', T, A, sel j⟩ :: ctx) (bs := .Binding x v :: bs)
          ⟨rfl, ⟨w', h0.symm ▸ he, hf (by simp [hd]), ⟨ht, hr'.1⟩, hr'.2⟩, hc⟩ (fun y U hy z hz => ?_)
          hws hs' hG2
        rw [lookup_var, lookup_var]
        split
        · rfl
        · exact hfv y U (List.mem_cons_of_mem _ hy) z hz
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hG2
        refine fieldAlts_ok hrec (bs := bs) hc (fun y U hy z hz => ?_) hws hs' hG2
        rw [lookup_var, hfv y U (List.mem_cons_of_mem _ hy) z hz]
        split
        · next hzx => exact absurd (hzx ▸ hz) (occursP_false hd hy)
        · rfl
    rcases hrest with ⟨g, hg, hgt⟩ | ⟨vs, ws', hp, hrs, hes, hfs⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
    · refine .inr ⟨v :: vs, w' :: ws', ⟨ht', hp⟩, ⟨hr, hrs⟩, ?_, fun h => .cons (hf (by simp [h])) (hfs h)⟩
      simp only [List.map_cons, hes, ← he, h0]

/-- The values of a tuple are of the types of parameters without names. -/
theorem forall₂_of_params {P : Program} {tenv : List TypeBinding} : ∀ {Ts : List Ty}
    {bs bs' : List Binding} {vs : List Value}, (∀ T ∈ Ts, "" ∉ fvT T) →
    (∀ z, z ≠ "" → lookup_var bs z = lookup_var bs' z) →
    ParamsTyped O P (.Env tenv bs) vs (Ts.map (.Param "")) →
    List.Forall₂ (fun v t => O.has_type P (.Env tenv bs') v t = true) vs Ts
  | [], _, _, [], _, _, _ => .nil
  | [], _, _, _ :: _, _, _, h => by simp [ParamsTyped] at h
  | _ :: _, _, _, [], _, _, h => by simp [ParamsTyped] at h
  | T :: Ts, bs, bs', v :: vs, hn, ha, h => by
    simp only [List.map_cons, ParamsTyped] at h
    have hT := hn T List.mem_cons_self
    refine .cons ?_ (forall₂_of_params (fun T h => hn T (List.mem_cons_of_mem _ h))
      (fun z hz => ?_) h.2)
    · rw [← has_type_agree hTW fun z hz => ha z fun h => hT (h ▸ hz)]; exact h.1
    · rw [lookup_var]; simp [hz, ha z hz]

theorem sigmaTyped_of_params {P : Program} {U : Ty} : ∀ {ps : List Param} {E : Env}
    {vs : List Value}, ParamsTyped O P E vs (ps ++ [.Param "" U]) → SigmaTyped O P E vs ps U
  | [], E, vs, h => by
    rcases vs with _ | ⟨v, _ | _⟩ <;> simp only [List.nil_append, ParamsTyped] at h
    · exact h.1
    · exact h.2.elim
  | .Param x T :: ps, E, vs, h => by
    rcases vs with _ | ⟨v, vs⟩ <;> simp only [List.cons_append, ParamsTyped] at h
    have h2 := sigmaTyped_of_params h.2
    rcases ps with _ | ⟨⟨y, V⟩, ps⟩
    · rcases vs with _ | ⟨v2, _ | _⟩ <;> simp only [SigmaTyped] at h2 ⊢
      exact ⟨h.1, h2⟩
    · rcases vs with _ | ⟨v2, vs⟩ <;> simp only [SigmaTyped] at h2 ⊢
      exact ⟨h.1, h2⟩

/-- The conditions of the values of a sort of the input. -/
theorem adtAlts_ok (hD : DataOk c.data) {rec : Alts}
    (hrec : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec)
    {full : Bool} {tenv : List TypeBinding} {z : SmtTerm} {sI : Id} {args : List Ty} {n : Id}
    {G : List SmtTerm} {bs : List Binding} (hz : AtTy c.data M z (.ADTType n []))
    (hG0 : G ∈ adtAlts c rec full tenv z sI args n) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C M .any full (.Env tenv bs) z
        (.ADTType sI args) (.ADTType n []) := by
  unfold adtAlts at hG0
  split at hG0
  · next d s0 tparams eq0 hfd hls =>
    split at hG0
    · cases hG0
    obtain ⟨hd, hdn⟩ := findData_spec hfd
    obtain ⟨i, -, hG⟩ := List.mem_flatMap.mp hG0
    split at hG
    · next c' fs' cond hci hcond =>
      split at hG
      · next cn sn fsn hfind =>
        split at hG
        · next cn1 s1 fields hlc =>
          split at hG
          · next hs1 =>
            obtain ⟨rfl, hK⟩ := hs1
            obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG
            obtain ⟨w, hw, he⟩ := hz
            obtain ⟨c2, ws, d2, i2, fs2, rfl, hc2, hn2, hvs⟩ := hasV_data hw
            obtain ⟨hd2, hci2⟩ := findCtor_spec hc2
            have hdd : d2 = d := data_eq_of_name hD.nodup hd2 hd (hn2.trans hdn.symm)
            subst hdd
            have hval : __smtx_model_eval M z =
                applyVs (.DtCons (nm d2.name) d2.decl i2) (ws.map (trV c.data)) := by
              rw [he]; simp only [trV, hc2, trVs_eq]
            by_cases hi : i2 = i
            · subst hi
              rw [hci] at hci2
              cases hci2
              have htst : __smtx_model_eval_dt_tester (nm d2.name) d2.decl i2
                  (trV c.data (.ADTV c' [] ws)) = .Boolean true := by
                rw [← he, hval]
                simp [__smtx_model_eval_dt_tester, head_applyVs, __smtx_apply_head_value,
                  native_veq]
              have hsel : ∀ j w, ws[j]? = some w → __smtx_model_eval M
                  (fieldT (nm d2.name) d2.decl i2 z (0 + j)) = trV c.data w := by
                intro j w hj
                rw [Nat.zero_add]
                have hlt : j < fs'.length := by
                  have := (List.getElem?_eq_some_iff.mp hj).1
                  have := hvs.length_eq
                  simp only [List.length_map] at this
                  omega
                obtain ⟨v1, hv1, hse⟩ := (eval_sel_of_tester (M := M) (j := j) hD hd hc2 hvs
                  htst).2.2 _ _ (List.getElem?_eq_getElem hlt)
                rw [hj] at hv1
                cases hv1
                refine fieldT_eval hval (by simp [hj]) ?_
                simp only [__smtx_model_eval, he]
                exact hse
              rcases fieldAlts_ok hO hTW hrec (ctx := []) (bs := []) (bs' := []) trivial
                (fun _ _ _ _ _ => rfl) hvs hsel hG1 with
                ⟨g, hg, hgt⟩ | ⟨vs, ws', hp, hrs, hes, hfs⟩
              · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
              · refine .inr ⟨.ADTV cn (erase_all (O.resolve_all tenv args)) vs, .ADTV c' [] ws',
                  ?_, fun h => ?_, ?_, .adt hK (vks_vrs_any hrs)⟩
                · rw [he]; simp only [trV, hc2, trVs_eq, hes]
                · rw [← hn2]; exact hasV_adt hc2 (hfs h)
                · exact (Lowered.has_type_adt hO hTW).mpr ⟨cn, _, vs, cn1, fields, s0, tparams, none, eq0,
                    rfl, hlc, hls, rfl, hp, fun f hf => by cases hf⟩
            · left
              unfold ctorCond at hcond
              split at hcond
              · next h as hsp =>
                split at hcond
                · next hh =>
                  subst hh
                  exfalso
                  rcases spineC_eval M z hsp with h | h
                  · rw [hval] at h
                    rcases List.eq_nil_or_concat (ws.map (trV c.data)) with h0 | ⟨l, x, h0⟩ <;>
                      rw [h0] at h
                    · cases h
                    · rw [List.concat_eq_append, applyVs_snoc] at h; cases h
                  · rw [hval] at h
                    have := (applyVs_cons_inj h).1
                    simp only [Prod.mk.injEq, true_and] at this
                    exact hi this
                · cases hcond
              · cases hcond
                refine ⟨_, List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
                simp only [__smtx_model_eval, hval, __smtx_model_eval_dt_tester, head_applyVs,
                  __smtx_apply_head_value, native_veq]
                simp [__smtx_model_eval_not, native_not, hi]
          · cases hG
        · cases hG
      · cases hG
    · cases hG
  · cases hG0

/-- The condition that a typing symbol does not hold of a term, or the term has the value of a
lowering of a value of its type. -/
theorem symsFor_ok {kOk : LK → Bool} (hkOk : ∀ k, kOk k = true → k.noFn = true)
    {P Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hcalls : CallsOk G O Pq c.data c.sigs 2 M) {tenv : List TypeBinding} {bs : List Binding}
    {z : SmtTerm} {T A : Ty} {L : List SmtTerm} {w : Value} (hw : HasV c.data w A)
    (he : __smtx_model_eval M z = trV c.data w) (hL : L ∈ symsFor kOk c tenv z T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨ ∃ C' k v v', (∃ T', C' = CF T') ∧ kOk k = true ∧
      trV c.data v' = trV c.data w ∧ LTyped O P c.names C' (.Env tenv bs) k T v v' := by
  obtain ⟨⟨g, k0, T0⟩, -, hm⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hL)
  simp only at hm
  split at hm
  · next g1 k T' s hf hs =>
    split at hm
    · next B hB =>
      split at hm
      · next hok =>
        cases hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨⟨hprop, hBA⟩, hk⟩, hsame⟩, hfn⟩ := hok
        have hBA := tyBeq_eq _ _ hBA
        subst hBA
        have hsS := List.mem_of_find?_eq_some hs
        have hname : s.name = g := by simpa using List.find?_some hs
        have hGg := hG _ _ _ _ hf
        rw [← hname] at hGg
        obtain ⟨b, hb⟩ : ∃ b, typingGS c.data O P c.names (CF T') (.Env [] []) k T' [w] =
            .Ok (.BoolV b) := ⟨_, rfl⟩
        have hcall : fcall G O Pq 2 s.name [] [] [w] = .Ok (.BoolV b) := by
          rw [fcall_graph hGg (by decide)]; exact hb
        have happ := hcalls.1 s hsS hprop [] [w] _ (by rw [hB]; exact .cons hw .nil) hcall
        have hev : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z) =
            .Boolean b := by
          rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
              = spine (.UConst (nm s.name) (s.toDef c.data).ty) [z] from rfl,
            eval_spine M _ _ rfl]
          simp only [List.map_cons, List.map_nil, he]
          simp only [List.map_cons, List.map_nil] at happ
          rw [happ]
          rfl
        cases b with
        | false =>
          refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
          show __smtx_model_eval_not _ = _
          rw [hev]; rfl
        | true =>
          obtain ⟨v', hv', k', hkk, v, hT0, hvk⟩ := typingGS_true_or hb
          have hT : LTyped O P c.names (CF T') (.Env [] []) k' T' v v' := by
            refine ⟨hT0.elim id fun ho => ?_, hvk⟩
            rcases Bool.or_eq_true_iff.mp hfn with h | h
            · rw [ho.1] at h; cases h
            · exact tyEq_eq _ _ _ h ▸ ho.2.1
          have hk' : k' = k := like_eq (hkOk k hk) hkk
          subst hk'
          refine .inr ⟨_, k', v, v', ⟨T', rfl⟩, hk, hv', ?_, hT.2⟩
          rw [has_type_sameClosed hTW hsame bs []]
          exact hT.1
      · cases hm
    · cases hm
  · cases hm

/-- The condition that a typing symbol does not hold of a term. -/
theorem symAlts_ok {P Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcalls : CallsOk G O Pq c.data c.sigs 2 M) {tenv : List TypeBinding} {bs : List Binding}
    {z : SmtTerm} {T A : Ty} {L : List SmtTerm} (hz : AtTy c.data M z A)
    {k : LK} (hL : L ∈ symAlts c k tenv z T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C M k false (.Env tenv bs) z T A := by
  obtain ⟨w, hw, he⟩ := hz
  refine (symsFor_ok hO hTW (fun k' hk => ?_) hG hcalls (bs := bs) hw he hL).imp_right
    fun ⟨_, k', v, v', ⟨_, rfl⟩, hk, hv', hT⟩ =>
      ⟨v, v', by rw [he, hv'], fun h => (by cases h), hT.1, ?_⟩
  · split at hk
    · revert hk; cases k' <;> simp [vrK, LK.noFn]
    · simp only [Bool.and_eq_true] at hk
      rw [LK.eqB_eq _ _ hk.1.1]; exact hk.2
  · split at hk
    · next h => exact (vrK_iff h).mpr (vr_mono (hle _) ((vrK_iff hk).mp hT.2))
    · simp only [Bool.and_eq_true] at hk
      have hkk := LK.eqB_eq _ _ hk.1.1
      subst hkk
      exact monoK_ok (hle _) hk.1.2 hT.2

/-- One of the conditions of `knownAlts` holds, or the term holds a value of the type. -/
theorem knownAlts_ok {P : Program} (hknown : GHold c.data O P c.names C CT M c.known) {k : LK}
    {full : Bool} {tenv : List TypeBinding} {bs : List Binding} {z : SmtTerm} {T A : Ty}
    {L : List SmtTerm} (hL : L ∈ knownAlts c k tenv z T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C M k full (.Env tenv bs) z T A := by
  obtain ⟨⟨G, r⟩, hr, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hL)
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  obtain ⟨hz, hc⟩ := hc
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hte, hA⟩, hk⟩, hT⟩ := hc
  refine (hknown _ _ hr).imp_right fun ⟨E, _, v, w, he, hw, ⟨ht, hv⟩, _⟩ => ?_
  rw [hte] at ht
  refine ⟨v, w, hz ▸ he, fun _ => tyBeq_eq _ _ hA ▸ hw,
    (has_type_sameClosed hTW hT bs E v).trans ht, ?_⟩
  rcases hk with ⟨h1, h2⟩ | h
  · exact (vrK_iff h2).mpr ((vrK_iff h1).mp hv)
  · exact LK.eqB_eq _ _ h ▸ hv

/-- `z` is a set of elements of the type `U`, unless one of the conditions holds. -/
def SetOk (D : List Data) (O : Oracle) (P : Program) (M : SmtModel) (E : Env) (U A : Ty)
    (f : SmtTerm → List (List SmtTerm)) : Prop :=
  ∀ z, ∀ G ∈ f z, (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ SetElems D O P M E z U A

omit [FunTyping] [FunCodes] hO hTW in
theorem or_both {G1 G2 : List SmtTerm} {p q r : Prop} (hr : p → q → r)
    (h1 : (∃ g ∈ G1, __smtx_model_eval M g = .Boolean true) ∨ p)
    (h2 : (∃ g ∈ G2, __smtx_model_eval M g = .Boolean true) ∨ q) :
    (∃ g ∈ G1 ++ G2, __smtx_model_eval M g = .Boolean true) ∨ r := by
  rcases h1 with ⟨g, hg, h⟩ | h1
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  rcases h2 with ⟨g, hg, h⟩ | h2
  · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
  exact .inr (hr h1 h2)

omit hO hTW in
/-- The conditions of a set by its parts are those of its elements. -/
theorem partAlts_ok (hD : DataOk c.data) {P : Program} {E : Env} {U A : Ty}
    {one sym : SmtTerm → List (List SmtTerm)}
    (hone : ∀ a, ∀ G ∈ one a, (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ElemTyped c.data O P E U A (__smtx_model_eval M a))
    (hsym : SetOk c.data O P M E U A sym) :
    SetOk c.data O P M E U A (partAlts (trT c.data A) one sym) := by
  let rec go : ∀ z, ∀ G ∈ partAlts (trT c.data A) one sym z,
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ SetElems c.data O P M E z U A
    | z, G, hG => by
      unfold partAlts at hG
      split at hG
      · split at hG
        · next h => subst h; exact .inr setElems_empty
        · cases hG
      · exact (hone _ G hG).imp_right (setElems_singleton hD)
      · next a b =>
        obtain ⟨G1, h1, G2, h2, rfl⟩ := bothAlts_mem hG
        exact or_both (setElems_union hD)
          ((List.mem_append.mp h1).elim (hsym a G1) (go a G1))
          ((List.mem_append.mp h2).elim (hsym b G2) (go b G2))
      · cases hG
  exact go

/-- One of the conditions of `elemAlts` holds, or the value of the term is a typed element. -/
theorem elemAlts_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data) {P : Program}
    {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding} {U A : Ty}
    (hc : CtxOk c.data O P c.names C CT M tenv ctx bs) (hUA : primOn U A = true)
    (hF : FragTy c.data A) {a : SmtTerm} {G : List SmtTerm} (hG : G ∈ elemAlts c rec tenv ctx U A a) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ElemTyped c.data O P (.Env tenv bs) U A (__smtx_model_eval M a) := by
  simp only [primOn, Bool.and_eq_true] at hUA
  obtain ⟨hpk, hU⟩ := hUA
  have hU := tyBeq_eq _ _ hU
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpk
  have hQ := (collPrim_spec hp).1.base (D := c.data)
  have hN : trT c.data A ≠ .None ∧ smtNoReal (trT c.data A) = true := by
    rcases (collPrim_spec hp).1 with h | h | ⟨_, _, h⟩ | h <;> rw [h] <;> simp [trT, smtNoReal]
  unfold elemAlts at hG
  split at hG
  · next ht =>
    simp only [decide_eq_true_eq] at ht
    have hT := hty.1 M a hwf (by rw [ht]; exact hN.1)
    rw [ht] at hT
    obtain ⟨wa, hea, hwa, -⟩ := QBindTy.value_of_typeof hD (.base hQ) hF hN.2 hT.1 hT.2
    refine (hrec _ _ _ _ _ _ _ _ _ hc ⟨wa, hwa, hea.symm⟩ hG).imp_right fun ⟨v, w', he', hf', hT', hr⟩ => ?_
    have hv := isPrim_ofV (ofV_has hO hTW hp hU hT')
    have := vr_prim hr hv
    subst this
    exact ⟨w', hf' rfl, he'.symm, hT'⟩
  · cases hG

/-- The conditions of a map of primitive keys and values. -/
theorem mapAlts_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    {P Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hcalls : CallsOk G O Pq c.data c.sigs 2 M)
    (hcs : ∀ g, c.consts g = true → ConstOk G O Pq g)
    {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding} {z : SmtTerm}
    {U W A B : Ty} {L : List SmtTerm} (hc : CtxOk c.data O P c.names C CT M tenv ctx bs)
    (hz : AtTy c.data M z (.MapType A B)) (hL : L ∈ mapAlts c rec tenv ctx z U W A B) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v, __smtx_model_eval M z = trV c.data v ∧ HasV c.data v (.MapType A B) ∧
        O.has_type P (.Env tenv bs) v (.MapType U W) = true ∧ VR c.names C v v := by
  unfold mapAlts at hL
  split at hL
  swap
  · cases hL
  next hUW =>
  simp only [Bool.and_eq_true] at hUW
  obtain ⟨hU, hW⟩ := hUW
  obtain ⟨w, hw, he⟩ := hz
  have hFM : FragTy c.data (.MapType A B) := hasV_fragTy hw
  have hw0 := hw
  obtain ⟨_, _, _, _, rfl, -, -, hFA, hFB, hKI, -, -⟩ := hasV_map hw
  suffices h : (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      MapElems c.data O P M (.Env tenv bs) z U W A B from
    h.imp_right (mapElems_typed hO hTW hD hU hW)
  split at hL
  · next m k v =>
    split at hL
    swap
    · cases hL
    next ht =>
    simp only [decide_eq_true_eq] at ht
    obtain ⟨G1, h1, G2, h2, rfl⟩ := bothAlts_mem hL
    obtain ⟨G3, h3, G4, h4, rfl⟩ := bothAlts_mem h1
    have hprim : ∀ {U A : Ty}, primOn U A = true → QBaseTy c.data A ∧ smtNoReal (trT c.data A) = true := by
      intro U A h
      simp only [primOn, Bool.and_eq_true] at h
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h.1
      refine ⟨(collPrim_spec hp).1.base (D := c.data), ?_⟩
      rcases (collPrim_spec hp).1 with h | h | ⟨_, _, h⟩ | h <;> rw [h] <;> simp [trT, smtNoReal]
    have hT := hty.1 M m hwf (by rw [ht]; simp [trT])
    rw [ht] at hT
    obtain ⟨wm, hem, hwm, -⟩ := QBindTy.value_of_typeof hD (.map (.base (hprim hU).1) (.base (hprim hW).1)) hFM
      (by simp only [trT, smtNoReal, (hprim hU).2, (hprim hW).2, Bool.and_self]) hT.1 hT.2
    have hm : (∃ g ∈ G2, __smtx_model_eval M g = .Boolean true) ∨
        MapElems c.data O P M (.Env tenv bs) m U W A B := by
      rcases List.mem_append.mp h2 with h2 | h2
      · exact (symsFor_ok hO hTW (fun _ => mapKind_noFn) hG hcalls hwm hem.symm h2).imp_right
          fun ⟨_, k, v, v', _, hk, hv', hT⟩ => mapElems_of_typed hO hTW hU hW hk hT hwm hem.symm hv'
      · exact (hrec _ _ _ _ _ _ _ _ _ hc ⟨wm, hwm, hem.symm⟩ h2).imp_right
          fun ⟨v, v', he', _, hT, hr⟩ => mapElems_of_typed (k := .any) hO hTW hU hW rfl ⟨hT, hr⟩ hwm
            hem.symm (he'.symm.trans hem.symm)
    exact or_both (fun h1 h2 => mapElems_store hD h2 h1.1 h1.2)
      (or_both And.intro (elemAlts_ok hO hTW hty hwf hD hrec hc hU hFA h3)
        (elemAlts_ok hO hTW hty hwf hD hrec hc hW hFB h4)) hm
  · next g T a =>
    split at hL
    swap
    · cases hL
    next hs =>
    obtain ⟨s, hsm, hs⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨hsc, hsp⟩, rfl⟩, rfl⟩, hB⟩ := hs
    split at hB
    swap
    · cases hB
    next B' hB' =>
    have hB := tyBeq_eq _ _ hB
    subst hB
    refine (elemAlts_ok hO hTW hty hwf hD hrec hc hW hFB hL).imp_right fun hel => ?_
    obtain ⟨x, hx, hxa, -⟩ := id hel
    obtain ⟨K', V', hfc⟩ := hcs _ hsc x [] []
    have happ := hcalls.1 s hsm hsp [] [x] _ (by rw [hB']; exact .cons hx .nil) (hfc 2 (by decide))
    refine mapElems_const (d := x) (K := K') (V := V') hw0 he ?_ (hxa ▸ hel)
    rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) a)
        = spine (.UConst (nm s.name) (s.toDef c.data).ty) [a] from rfl, eval_spine M _ _ rfl]
    simp only [List.map_cons, List.map_nil, ← hxa]
    simp only [List.map_cons, List.map_nil] at happ
    exact happ
  · cases hL

/-- The conditions of a set of primitive values. -/
theorem setAlts_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    {P Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hcalls : CallsOk G O Pq c.data c.sigs 2 M)
    {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding} {z : SmtTerm}
    {U A : Ty} {L : List SmtTerm} (hc : CtxOk c.data O P c.names C CT M tenv ctx bs)
    (hz : AtTy c.data M z (.SetType A)) (hL : L ∈ setAlts c rec tenv ctx z U A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C M .any true (.Env tenv bs) z (.SetType U) (.SetType A) := by
  unfold setAlts at hL
  split at hL
  swap
  · cases hL
  next hUA =>
  have hUA' := hUA
  simp only [primOn, Bool.and_eq_true] at hUA'
  obtain ⟨hpk, hU⟩ := hUA'
  have hU := tyBeq_eq _ _ hU
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpk
  have hzz := hz
  obtain ⟨w, hw, he⟩ := hz
  obtain ⟨-, -, -, -, hF, -⟩ := hasV_set hw
  have hFS : FragTy c.data (.SetType A) := hasV_fragTy hw
  have hQ := (collPrim_spec hp).1.base (D := c.data)
  have hN : trT c.data A ≠ .None ∧ smtNoReal (trT c.data A) = true := by
    rcases (collPrim_spec hp).1 with h | h | ⟨_, _, h⟩ | h <;> rw [h] <;> simp [trT, smtNoReal]
  have hsym : SetOk c.data O P M (.Env tenv bs) U A (setSyms c tenv U A) := by
    intro a G1 hG1
    unfold setSyms at hG1
    split at hG1
    · next ht =>
      simp only [decide_eq_true_eq] at ht
      have hT := hty.1 M a hwf (by rw [ht]; simp [trT])
      rw [ht] at hT
      obtain ⟨wa, hea, hwa, -⟩ := QBindTy.value_of_typeof hD (.set (.base hQ)) hFS
        (by simpa only [trT, smtNoReal] using hN.2) hT.1 hT.2
      have hea := hea.symm
      exact (symsFor_ok hO hTW (fun _ => setKind_noFn) hG hcalls hwa hea hG1).imp_right
        fun ⟨_, k, v, v', _, hk, hv', hT⟩ => setElems_of_typed hO hTW hUA hk hT hwa hea hv' hD
    · cases hG1
  have hone := fun a G1 => elemAlts_ok hO hTW hty hwf hD hrec hc hUA hF (a := a) (G := G1)
  suffices h : (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      SetElems c.data O P M (.Env tenv bs) z U A from
    h.imp_right fun h => by
      obtain ⟨v, w', he', hw', hT, hr⟩ := setElems_typed hO hTW hD (C := C) (K := c.names) hUA hw he h
      exact ⟨v, w', he', fun _ => hw', hT, hr⟩
  rcases List.mem_append.mp hL with hL | hL
  · rcases List.mem_append.mp hL with hL | hL
    · exact partAlts_ok hD hone hsym z L hL
    · rw [List.mem_singleton.mp hL]
      obtain ⟨m, hm⟩ : ∃ m, __smtx_model_eval M z = .Set m := by
        obtain ⟨B, xs, rfl, -⟩ := hasV_set hw
        exact ⟨_, by rw [he, trV]⟩
      by_cases h0 : m = .default (trT c.data A) (.Boolean false)
      · exact .inr ⟨[], by rw [hm, h0]; rfl, fun _ h => by cases h⟩
      · refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
        show __smtx_model_eval_not (__smtx_model_eval_eq _ _) = _
        rw [hm, eval_set_empty]
        simp [__smtx_model_eval_eq, native_veq, h0, __smtx_model_eval_not, native_not]
  · obtain ⟨G1, h1, G2, h2, rfl⟩ := bothAlts_mem hL
    exact or_both (fun h1 h2 => setElems_rest hD hzz h2 h1) (hsym _ G1 h1) (hone _ G2 h2)

omit [FunTyping] [FunCodes] hO hTW in
/-- The characters of the strings of the query are those of the strings of the input. -/
theorem valid_chars_of : ∀ {xs : List Int}, (∀ c ∈ xs, 0 ≤ c ∧ c < 196608) → valid_chars xs = true
  | [], _ => by unfold valid_chars; rfl
  | c :: xs, h => by
    unfold valid_chars
    have := h c List.mem_cons_self
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨this.1, by omega⟩, valid_chars_of fun d hd => h d (.tail _ hd)⟩

/-- A term of a type of the query whose values are all lowerings of values of a primitive type holds
one. -/
theorem leafOk_ok {D : List Data} {P : Program} {K : Id → Option Id} {E : Env} {k : LK} {full : Bool}
    {z : SmtTerm} {T A : Ty} (h : leafOk k T A = true) (hz : AtTy D M z A) :
    Got D O P K C M k full E z T A := by
  obtain ⟨w, hw, he⟩ := hz
  unfold leafOk at h
  split at h
  · cases w <;> try no_hasV hw
    exact ⟨_, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr rfl, (vrK_iff h).mpr (.prim rfl)⟩
  · cases w <;> try no_hasV hw
    exact ⟨_, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr rfl, (vrK_iff h).mpr (.prim rfl)⟩
  · cases w <;> try no_hasV hw
    refine ⟨_, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr ?_, (vrK_iff h).mpr (.prim rfl)⟩
    simp only [HasV] at hw
    exact valid_chars_of hw
  · cases w <;> try no_hasV hw
    refine ⟨_, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr ?_, (vrK_iff h).mpr (.prim rfl)⟩
    simp only [HasV] at hw
    obtain ⟨q, rfl, rfl⟩ := hw
    simp [prim_has_type, rat_canon q, q.den_pos]
  · next s w0 s' w1 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    cases w <;> try no_hasV hw
    have hw0 := hw
    simp only [HasV] at hw
    obtain ⟨rfl, rfl, h1, h2, h3⟩ := hw
    rcases h with ⟨rfl, hk⟩ | ⟨⟨hs, hs'⟩, hk⟩
    · refine ⟨_, _, he, fun _ => hw0, (has_type_prim hO hTW (by simp)).mpr ?_,
        (vrK_iff hk).mpr (.prim rfl)⟩
      simp [prim_has_type, pow2_eq (Int.le_of_lt h1), h2, h3]
    · split at hk
      · simp only [decide_eq_true_eq] at hk
        subst hk
        simp only [Bool.not_eq_true'] at hs'
        subst hs hs'
        refine ⟨.BVV true _ _, _, he, fun _ => hw0, (has_type_prim hO hTW (by simp)).mpr ?_,
          ⟨_, rfl, rfl⟩⟩
        simp [prim_has_type, pow2_eq (Int.le_of_lt h1), h2, h3]
      · cases hk
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hk⟩ := h
    cases w <;> try no_hasV hw
    have hw0 := hw
    simp only [HasV] at hw
    obtain ⟨rfl, rfl, h1, h2, h3⟩ := hw
    split at hk
    · refine ⟨.CharV _, _, he, fun _ => hw0, (has_type_prim hO hTW (by simp)).mpr ?_, ⟨_, rfl, rfl⟩⟩
      simp only [prim_has_type, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h2, by simpa using h3⟩
    · cases hk
  · obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
    cases hvs
    split at h
    · exact ⟨.UnitV, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr rfl, rfl, rfl⟩
    · cases h
  · cases h

omit hO hTW in
/-- The negation that `boolNeg` gives of a predicate holds, or the predicate does. -/
theorem boolNeg_ok {P : Program} (hpr : PredEvalOk c.data O P c.names C CT M c.pr)
    (hbl : BoolsOk c.data O P c.names C CT M c.bools) {tenv : List TypeBinding} {ctx : List CVar}
    {bs : List Binding} (hc : CtxOk c.data O P c.names C CT M tenv ctx bs) {p : Expr} {t : SmtTerm}
    (ht : t ∈ boolNeg c tenv ctx p) :
    __smtx_model_eval M t = .Boolean true ∨ Evs O P (.Env tenv bs) p (.BoolV true) := by
  unfold boolNeg at ht
  split at ht
  swap
  · cases ht
  next hk =>
  obtain ⟨b, m, hm⟩ := hbl _ _ _ _ hk hc
  cases b with
  | true => exact .inr ⟨m, hm⟩
  | false =>
    obtain ⟨m, hm⟩ := evs_not ⟨m, hm⟩
    exact .inl (hpr tenv _ _ _ hc ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t
      (List.mem_of_mem_head? (Option.mem_toList.mp ht)))

/-- One step of `build` is sound where the steps under it are. -/
theorem buildStep_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    {Pq : Program} {Gr : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      Gr g = some (typingGS c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hcalls : CallsOk Gr O Pq c.data c.sigs 2 M) (hcs : ∀ g, c.consts g = true → ConstOk Gr O Pq g)
    {rec : Alts} (hrec : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec) :
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (buildStep c rec) := by
  have hGr := hG
  clear hG
  intro k full tenv ctx bs z T A G hc hz hG
  unfold buildStep at hG
  split at hG
  · next hl => exact .inr (leafOk_ok hO hTW hl hz)
  split at hG
  · -- a refinement
    next y U p _ =>
    split at hG
    swap
    · cases hG
    next k' hk' =>
    simp only at hG
    split at hG
    · next ts hts =>
      obtain ⟨qs, hqs, hts⟩ := Option.bind_eq_some_iff.mp hts
      obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG
      rcases hrec _ _ _ _ _ _ _ _ _ hc hz hG1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
      have hc' : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv
          (⟨y, k', U, A, z⟩ :: ctx) (.Binding y v :: bs) :=
        have hr' := boundK_ok hk' hr
        ⟨rfl, ⟨w, he, hf rfl, ⟨hT, hr'.1⟩, hr'.2⟩, hc⟩
      rcases negs_ok hO hfk 32 hqs (ctxK_ok hO hTW hc')
          (fun h => by simpa [env_types] using h) with ⟨m, hm⟩ | ⟨q, hq, m, hm⟩
      · exact .inr ⟨v, w, he, fun _ => hf rfl,
          (has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hr⟩
      · obtain ⟨l, hl, hsub⟩ := allSome_spec hts q hq
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact .inl ⟨t, List.mem_append_right _ (hsub (List.mem_singleton_self _)),
          hpr tenv _ _ _ hc' ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩
    · obtain ⟨t, ht, hG⟩ := List.mem_flatMap.mp hG
      obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG
      rcases hrec _ _ _ _ _ _ _ _ _ hc hz hG1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
      have hc' : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv
          (⟨y, k', U, A, z⟩ :: ctx) (.Binding y v :: bs) :=
        have hr' := boundK_ok hk' hr
        ⟨rfl, ⟨w, he, hf rfl, ⟨hT, hr'.1⟩, hr'.2⟩, hc⟩
      rcases boolNeg_ok hpr hbl hc' ht with h | ⟨m, hm⟩
      · exact .inl ⟨t, List.mem_append_right _ (List.mem_singleton_self _), h⟩
      · exact .inr ⟨v, w, he, fun _ => hf rfl,
          (has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hr⟩
  · -- a type parameter
    next x =>
    split at hG
    · next y U uenv hl =>
      rcases hrec _ _ uenv [] [] _ _ _ _ trivial hz hG with h | ⟨v, w, he, hf, hT, hr⟩
      · exact .inl h
      · exact .inr ⟨v, w, he, hf, (has_type_tparam_bound hO hTW (env := .Env _ _) hl).mpr hT, hr⟩
    · cases hG
  · -- a tuple
    next Ts As =>
    split at hG
    · next s dd ks hTT hks =>
      split at hG
      · next hn =>
        obtain ⟨w, hw, he⟩ := hz
        obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
        rcases fieldAlts_ok hO hTW hrec hc (bs' := bs) (fun _ _ _ _ _ => rfl) hvs
          (tuple_fields hD he hw hTT) hG with h | ⟨vs, ws', hp, hrs, hes, hfs⟩
        · exact .inl h
        · refine .inr ⟨.TupleV vs, .TupleV ws', ?_, fun h => ?_, ?_, compKs_ok hks hrs⟩
          · rw [he, trV_tuple_congr hes]
          · exact hasV_tuple_of (hasV_fragTy hw) (hfs h)
          · refine (has_type_tuple hO hTW).mpr ⟨vs, rfl, forall₂_of_params hO hTW (fun T hT => ?_)
              (fun _ _ => rfl) hp⟩
            simpa using List.all_eq_true.mp hn T hT
      · cases hG
    · cases hG
  · -- a dependent tuple
    next ps U As =>
    split at hG
    · next s dd ks hTT hks =>
      obtain ⟨w, hw, he⟩ := hz
      obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
      rcases fieldAlts_ok hO hTW hrec hc (bs' := bs) (fun _ _ _ _ _ => rfl) hvs
        (tuple_fields hD he hw hTT) hG with h | ⟨vs, ws', hp, hrs, hes, hfs⟩
      · exact .inl h
      · refine .inr ⟨.TupleV vs, .TupleV ws', ?_, fun h => ?_, ?_, compKs_ok hks hrs⟩
        · rw [he, trV_tuple_congr hes]
        · exact hasV_tuple_of (hasV_fragTy hw) (hfs h)
        · exact (has_type_sigma hO hTW).mpr ⟨vs, rfl, sigmaTyped_of_params hO hTW hp⟩
    · cases hG
  · -- a datatype
    split at hG
    · next hk =>
      exact (adtAlts_ok hO hTW hD hrec hz hG).imp_right fun ⟨v, w, he, hf, hT, hr⟩ =>
        ⟨v, w, he, hf, hT, (vrK_iff hk).mpr hr⟩
    · cases hG
  · -- a set
    split at hG
    · next hk =>
      refine (setAlts_ok hO hTW hty hwf hD hGr hcalls hrec hc hz hG).imp_right
        fun ⟨v, w, he, hf, hT, hr⟩ => ⟨v, w, he, fun _ => hf rfl, hT, ?_⟩
      rcases Bool.or_eq_true_iff.mp hk with hk | hk
      · exact (vrK_iff hk).mpr hr
      · exact vk_of_anyTo _ _ v w (hf rfl) hk hr
    · cases hG
  · -- a map
    split at hG
    · next hk =>
      refine (mapAlts_ok hO hTW hty hwf hD hGr hcalls hcs hrec hc hz hG).imp_right
        fun ⟨v, he, hw, hT, hr⟩ => ⟨v, v, he, fun _ => hw, hT, ?_⟩
      rcases Bool.or_eq_true_iff.mp hk with hk | hk
      · exact (vrK_iff hk).mpr hr
      · exact vk_mapKind hk hw hr
    · cases hG
  · cases hG

/-- What `build` gives is sound at every depth. -/
theorem build_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcalls : CallsOk G O Pq c.data c.sigs 2 M)
    (hknown : GHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.known)
    (hcs : ∀ g, c.consts g = true → ConstOk G O Pq g) :
    ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (build c n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
  | n + 1 => by
    intro k full tenv ctx bs z T A L hc hz hL0
    rcases List.mem_append.mp hL0 with hL | hL0
    · exact knownAlts_ok hO hTW hknown hL
    rcases List.mem_append.mp hL0 with hL | hL
    · split at hL
      · cases hL
      · next hf =>
        rw [Bool.not_eq_true] at hf
        subst hf
        exact symAlts_ok hO hTW hG hle hcalls hz hL
    · exact buildStep_ok hO hTW hty hwf hD hfk hpr hbl hG hcalls hcs
        (build_ok hty hwf hD hfk hpr hbl hG hle hcalls hknown hcs n) _ _ _ _ _ _ _ _ _ hc hz hL


end
end Sound

end Inox.TypedTerms
