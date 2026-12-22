/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Clauses
import Inox.TypedTerms.Literals
import Inox.TypedTerms.Negation
import Inox.TypedTerms.Query
import Inox.TypedTerms.SetTerms
import Inox.Reached.Total
import Inox.Joined.TypingGraphTy

/-!
# The typing of a term from the parts of its value

The query guards the instances of the quantifiers of the input by typings of their terms, which it
may unfold: the typing of an integer `z` by `{x: BigInt | x > 0}` is `z > 0`. `buildClauses` gives
the converse of the clauses of `Inox.TypedTerms.Clauses`: that a term is of a type where its
unfolded typing holds, for the types of the typing symbols of the query.

`build` gives, for a term `z` and a type `T` of the input, lists of conditions, each of which has
one that holds, unless `z` holds the lowering of a value of `T` (`RecOk`):

- a value of a primitive type is of it, without conditions;
- a value of the base of a refinement is of the refinement, unless its predicate doesn't hold:
  one of its negations holds then (`negs_ok`), which `pr` translates as any other predicate;
- a value of a datatype is of a sort of the input, unless one of its fields isn't of the type that
  the sort gives it, for each constructor of the input, where each field is in scope of the types
  of those after it, and likewise the components of tuples and of dependent tuples;
- a set of refined primitive values whose elements the query writes out is of the type of these sets,
  unless one of its elements isn't of the type of the elements;
- a type parameter is what it stands for, in its own type environment;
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

/-- What `build` reads: the datatypes of the query, the functions, the constructors and
the sorts of the input, the names of
the constructors that these are lowered to at their type arguments, the functions of the query and its typing symbols, the
functions of the input whose calls have values, and the translation of its predicates. -/
structure BuildSig where
  data : List Data
  funs : List FunDef
  ctors : List Constructor
  sorts : List ADTSort
  names : Id → List Ty → Option Id
  sigs : List Sig
  tys : List (Id × LK × Ty)
  fk : GFK
  pr : PredTr
  /-- the types whose typing symbols read all the codes of function values (`CodesAtTy`) -/
  allC : Ty → Bool

/-- The conditions under which a term may not hold a value of a type, in several ways, for a term
whose value is of a type of the query. The flag asks for a value of that type. -/
abbrev Alts := Bool → List TypeBinding → List CVar → SmtTerm → Ty → Ty → List (List SmtTerm)

/-- The most ways that are kept. -/
def altCap : Nat := 8

/-- The variable `x` occurs in the types of the parameters. -/
def occursP (x : Id) (ps : List Param) : Bool :=
  ps.any fun | .Param _ T => (fvT T).contains x

/-- The conditions of the values of the parameters `ps`, of the types `As` of the query, whose
terms are `sel j`, `sel (j + 1)`, …: each in the scope of those before it that it mentions. -/
def fieldAlts (rec : Alts) (full : Bool) (sel : Nat → SmtTerm) (tenv : List TypeBinding) :
    List CVar → Nat → List Param → List Ty → List (List SmtTerm)
  | _, _, [], [] => [[]]
  | ctx, j, .Param x T :: ps, A :: As =>
    let dep := occursP x ps
    let rest := fieldAlts rec full sel tenv
      (if dep then ⟨x, .any, T, A, sel j⟩ :: ctx else ctx) (j + 1) ps As
    ((rec (full || dep) tenv ctx (sel j) T A).flatMap fun G => rest.map (G ++ ·)).take altCap
  | _, _, _, _ => []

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
      match c.ctors.find? fun
        | .Constructor cn s _ =>
          c.names cn (erase_all (Intended.resolveA tenv args)) == some c' && s == sI with
      | some (.Constructor cn _ _) => match lookup_ctor c.ctors cn with
        | .Ok (.Constructor _ s1 fields) =>
          if s1 = sI ∧ c.names cn (erase_all (Intended.resolveA tenv args)) = some c' then
            (fieldAlts rec full (fieldT (nm d.name) d.decl i z) (bind_types tparams args tenv) [] 0
              fields (fs'.map Prod.snd)).map (cond ++ ·)
          else []
        | _ => []
      | none => []
    | _, _ => []
  | _, _ => []

/-- The condition that a typing symbol of the type `T` does not hold of `z`. -/
def symAlts (c : BuildSig) (tenv : List TypeBinding) (z : SmtTerm) (T A : Ty) :
    List (List SmtTerm) :=
  (c.tys.filterMap fun (g, _) =>
    match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
    | some (_, k, T'), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && tyBeq B A && kindLe k .any && sameClosed tenv T T' then
          some [.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)]
        else none
      | _ => none
    | _, _ => none).take 1

/-- The conditions of a set of values of the refined primitive type `T`, of the type `A` of the query,
that is made of the empty set, singletons and unions: those of its elements. -/
def setAlts (c : BuildSig) (rec : Alts) (tenv : List TypeBinding) (ctx : List CVar) (z : SmtTerm)
    (T A : Ty) : List (List SmtTerm) :=
  match collPrim (stripRefs T), setTerms (trT c.data A) z with
  | some _, some ts =>
    if tyBeq (stripRefs T) A && ts.all fun t => decide (__smtx_typeof t = trT c.data A) then
      allAlts altCap (fun t => rec true tenv ctx t T A) ts
    else []
  | _, _ => []

/-- One step of `build`, without the typing symbols of `T` itself. -/
def buildStep (c : BuildSig) (rec : Alts) : Alts := fun full tenv ctx z T A =>
  match T, A with
  | .IntegerType, .IntegerType => [[]]
  | .BooleanType, .BooleanType => [[]]
  | .BVType s w, .BVType s' w' => if s = s' ∧ w = w' then [[]] else []
  | .RefinementType y U p, A =>
    let ctx' := ⟨y, .any, U, A, z⟩ :: ctx
    match (negs tenv.isEmpty c.funs c.fk 32 (ctxK tenv ctx') p).bind
        (allSome fun q => ((c.pr tenv ctx' q).head?.map ([·]))) with
    | some ts => (rec true tenv ctx z U A).map (· ++ ts)
    | none => []
  | .TypeParameter x, A => match lookup_type tenv x with
    | some (.TypeBinding _ U uenv) => rec full uenv [] z U A
    | none => []
  | .TupleType Ts, .TupleType As => match trT c.data (.TupleType As) with
    | .Datatype s dd =>
      if Ts.all fun T => !(fvT T).contains "" then
        fieldAlts rec full (fieldT s dd 0 z) tenv ctx 0 (Ts.map (.Param "")) As
      else []
    | _ => []
  | .SigmaType ps U, .TupleType As => match trT c.data (.TupleType As) with
    | .Datatype s dd => fieldAlts rec full (fieldT s dd 0 z) tenv ctx 0 (ps ++ [.Param "" U]) As
    | _ => []
  | .ADTType sI args, .ADTType n [] => adtAlts c rec full tenv z sI args n
  | .SetType T, .SetType A => setAlts c rec tenv ctx z T A
  | _, _ => []

/-- The conditions under which `z`, a value of the type `A` of the query, may not hold a value of
the type `T` of the input, where the variables of `ctx` have the values of their terms, to the
depth `n`: in several ways, each with a condition that holds then. -/
def build (c : BuildSig) : Nat → Alts
  | 0 => fun _ _ _ _ _ _ => []
  | n + 1 => fun full tenv ctx z T A =>
    (if full then [] else symAlts c tenv z T A) ++ buildStep c (build c n) full tenv ctx z T A

mutual
/-- The lowerings of values of the type `A` of the query are of the kind `k`. -/
def anyTo : LK → Ty → Bool
  | .tuple ks, .TupleType As => anyTos ks As
  | .set (.prim p), .SetType A => decide (collPrim A = some p)
  | k, _ => kindLe .any k
/-- `anyTo` of the components of a tuple. -/
def anyTos : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, A :: As => anyTo k A && anyTos ks As
  | _, _ => false
end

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

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols, each from
the conditions that `alts` gives. A condition on literals that never holds is left out: the clause for
`1` and the integers above zero is its typing, without `(not (> 1 0))`. -/
def altsClauses (c : BuildSig) (alts : Alts) (ks : List SmtTerm) : List SmtTerm :=
  (c.tys.map (·.1)).eraseDups.flatMap fun g =>
    match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
    | some (_, k, T), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && realFreeT c.data && noRealT B && anyTo k B && c.allC T then
          ks.flatMap fun z =>
            if decide (__smtx_typeof z = trT c.data B) && decide (__smtx_typeof z ≠ .None) then
              (alts (!kindLe .any k) [] [] z T B).filterMap fun L =>
                let t := orAll (L.filter (!refuted ·)) (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
                if __smtx_typeof t = .Bool then some t else none
            else []
        else []
      | _ => []
    | _, _ => []

/-- The clauses of `altsClauses` whose conditions are those of `build`. -/
def buildClauses (c : BuildSig) (n : Nat) (ks : List SmtTerm) : List SmtTerm :=
  altsClauses c (buildStep c (build c n)) ks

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

/-- The lowering reads the values of the constructors that `K` names as they are: they aren't
quotients. -/
def OwnNames (K : Id → List Ty → Option Id) (C : Codes) : Prop :=
  ∀ c tps c', K c tps = some c' → ∀ vs, C.rep c tps vs = vs

/-- `z` holds the lowering of a value of the type `T` of the input, which is of the type `A` of the
query where `full` says so. -/
def Got (D : List Data) (O : Oracle) (P : Program) (K : Id → List Ty → Option Id) (C : Codes) (M : SmtModel)
    (full : Bool) (E : Env) (z : SmtTerm) (T A : Ty) : Prop :=
  ∃ v w, __smtx_model_eval M z = trV D w ∧ (full = true → HasV D w A) ∧
    O.has_type P E v T = true ∧ VR K C v w

/-- One of the conditions holds, or the term holds a value of the type. -/
def RecOk (D : List Data) (O : Oracle) (P : Program) (K : Id → List Ty → Option Id) (C : Codes) (CT : DCodes)
    (M : SmtModel) (rec : Alts) : Prop :=
  ∀ full tenv ctx bs z T A G, CtxOk D O P K C CT M tenv ctx bs → AtTy D M z A →
    G ∈ rec full tenv ctx z T A →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ Got D O P K C M full (.Env tenv bs) z T A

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

theorem vks_of_anyTos {D : List Data} {K : Id → List Ty → Option Id} : ∀ {ks : List LK} {As : List Ty}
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
theorem vk_of_anyTo {D : List Data} {K : Id → List Ty → Option Id} (k : LK) (A : Ty) (v w : Value)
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
          exact Inox.Joined.pw_self fun x hx => (collPrim_has (T := fun _ _ => none)
            (Cd := { code := fun _ _ => False }) ha (hxs x hx)).2
      | _ => exact absurd ha hk
    | _ => exact absurd ha hk
  | _ => exact absurd ha hk
termination_by sizeOf k
decreasing_by
  have := List.sizeOf_lt_of_mem hk
  subst_vars
  simp_wf
  omega

open Classical in
/-- The clauses of conditions that are sound hold in the models where the typing symbols of the query
are those of its types. -/
theorem altsClauses_sound (hty : LogosTyping) (hwf : model_wf M)
    (hS : SigOk c.data c.sigs) {alts : Alts} (halts : RecOk c.data O P c.names C CT M alts)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hallC : ∀ T, c.allC T = true → CF T = C)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (ks : List SmtTerm) :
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
  obtain ⟨⟨⟨⟨hprop, hR⟩, hflat⟩, hk⟩, hall⟩ := hok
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
  have hT := hty.1 M z hwf hzt.2
  rw [hzt.1] at hT
  obtain ⟨w, hw, he⟩ := typed_inv1 hS.data (realFreeT_of hR) hBf (noRealT_sound hflat) hT.1 hT.2
  refine orAll_true hty hwf hb (Or.imp_left holds_not_refuted ?_)
  refine (halts _ [] [] [] z T B L trivial ⟨w, hw, he⟩ hL).imp_right
    fun ⟨v, w', he', hf', hT', hr⟩ => ?_
  have hGg := hG _ _ _ _ hf
  rw [← hname, hallC T hall] at hGg
  have hVK : VK c.names C k v w' := by
    by_cases hk1 : kindLe .any k = true
    · exact kindLe_sound (k := .any) hk1 hr
    · exact vk_of_anyTo k B v w' (hf' (by simpa using hk1)) hk hr
  have hcall : fcall G O Pq 1 s.name [] [] [w] = .Ok (.BoolV true) := by
    rw [fcall_graph hGg (by decide)]
    unfold typingGS
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_true
      (show ∃ v', trV c.data v' = trV c.data w ∧ TypingAt O _ c.names C (.Env [] []) k T v'
        from ⟨w', he'.symm.trans he, typingAt_of ⟨v, hT', hVK⟩⟩))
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
theorem ctxK_ok {D : List Data} {P : Program} {K : Id → List Ty → Option Id} {tenv : List TypeBinding} :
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
theorem fieldAlts_ok {D : List Data} {P : Program} {K : Id → List Ty → Option Id} {rec : Alts}
    (hrec : RecOk D O P K C CT M rec) {full : Bool} {sel : Nat → SmtTerm}
    {tenv : List TypeBinding} : ∀ {ps : List Param} {As : List Ty} {ctx : List CVar}
    {bs bs' : List Binding} {j : Nat} {ws : List Value} {G : List SmtTerm},
    CtxOk D O P K C CT M tenv ctx bs →
    (∀ x T, Param.Param x T ∈ ps → ∀ z ∈ fvT T, lookup_var bs z = lookup_var bs' z) →
    List.Forall₂ (HasV D) ws As →
    (∀ i w, ws[i]? = some w → __smtx_model_eval M (sel (j + i)) = trV D w) →
    G ∈ fieldAlts rec full sel tenv ctx j ps As →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ vs ws', ParamsTyped O P (.Env tenv bs') vs ps ∧ VRs K C vs ws' ∧
        ws'.map (trV D) = ws.map (trV D) ∧ (full = true → List.Forall₂ (HasV D) ws' As)
  | [], [], _, _, _, _, ws, _, _, _, hw, _, _ => by
    cases hw
    exact .inr ⟨[], [], trivial, .nil, rfl, fun _ => .nil⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | .Param x T :: ps, A :: As, ctx, bs, bs', j, _, G, hc, hfv, .cons (a := w) (l₁ := ws) hw hws, hs, hG => by
    simp only [fieldAlts] at hG
    obtain ⟨G1, hG1, hG⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hG)
    obtain ⟨G2, hG2, rfl⟩ := List.mem_map.mp hG
    have h0 : __smtx_model_eval M (sel j) = trV D w := hs 0 w rfl
    have hs' : ∀ i w', ws[i]? = some w' → __smtx_model_eval M (sel (j + 1 + i)) = trV D w' := by
      intro i w' hi
      have := hs (i + 1) w' (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    rcases hrec _ _ _ _ _ _ _ _ hc ⟨w, hw, h0⟩ hG1 with ⟨g, hg, hgt⟩ | ⟨v, w', he, hf, ht, hr⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    have ht' : O.has_type P (.Env tenv bs') v T = true := by
      rw [← has_type_agree hTW (hfv x T List.mem_cons_self)]; exact ht
    have hrest : (∃ g ∈ G2, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws', ParamsTyped O P (.Env tenv (.Binding x v :: bs')) vs ps ∧ VRs K C vs ws' ∧
          ws'.map (trV D) = ws.map (trV D) ∧ (full = true → List.Forall₂ (HasV D) ws' As) := by
      cases hd : occursP x ps with
      | true =>
        simp only [hd, ↓reduceIte] at hG2
        refine fieldAlts_ok hrec (ctx := ⟨x, .any, T, A, sel j⟩ :: ctx) (bs := .Binding x v :: bs)
          ⟨rfl, ⟨w', h0.symm ▸ he, hf (by simp [hd]), ⟨ht, hr⟩, hr⟩, hc⟩ (fun y U hy z hz => ?_)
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
    · refine .inr ⟨v :: vs, w' :: ws', ⟨ht', hp⟩, .cons hr hrs, ?_, fun h => .cons (hf (by simp [h])) (hfs h)⟩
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
theorem adtAlts_ok (hD : DataOk c.data) (hOwn : OwnNames c.names C) {rec : Alts}
    (hrec : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec)
    {full : Bool} {tenv : List TypeBinding} {z : SmtTerm} {sI : Id} {args : List Ty} {n : Id}
    {G : List SmtTerm} {bs : List Binding} (hz : AtTy c.data M z (.ADTType n []))
    (hG0 : G ∈ adtAlts c rec full tenv z sI args n) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C M full (.Env tenv bs) z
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
              · rw [← Intended.soundRest_resolve_all_eq hO.toSoundRest] at hK
                refine .inr ⟨.ADTV cn (erase_all (O.resolve_all tenv args)) vs, .ADTV c' [] ws',
                  ?_, fun h => ?_, ?_, .adt hK (by rw [hOwn _ _ _ hK]; exact hrs)⟩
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

/-- The condition that a typing symbol does not hold of a term. -/
theorem symAlts_ok {P Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) {tenv : List TypeBinding} {bs : List Binding}
    {z : SmtTerm} {T A : Ty} {L : List SmtTerm} (hz : AtTy c.data M z A)
    (hL : L ∈ symAlts c tenv z T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C M false (.Env tenv bs) z T A := by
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
        obtain ⟨⟨⟨hprop, hBA⟩, hk⟩, hsame⟩ := hok
        have hBA := tyBeq_eq _ _ hBA
        subst hBA
        obtain ⟨w, hw, he⟩ := hz
        have hsS := List.mem_of_find?_eq_some hs
        have hname : s.name = g := by simpa using List.find?_some hs
        have hGg := hG _ _ _ _ hf
        rw [← hname] at hGg
        obtain ⟨b, hb⟩ : ∃ b, typingGS c.data O P c.names (CF T') (.Env [] []) k T' [w] =
            .Ok (.BoolV b) := ⟨_, rfl⟩
        have hcall : fcall G O Pq 1 s.name [] [] [w] = .Ok (.BoolV b) := by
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
          obtain ⟨v', hv', k', hkk, v, hT⟩ := typingGS_true hb
          have hk' : k' = k := by
            refine like_eq ?_ hkk
            revert hk; cases k <;> simp [kindLe, LK.eqB, LK.noFn]
          subst hk'
          refine .inr ⟨v, v', by rw [he, hv'], fun h => (by cases h), ?_,
            vr_mono (hle _) (kindLe_sound (k' := .any) hk hT.2)⟩
          rw [has_type_sameClosed hTW hsame bs []]
          exact hT.1
      · cases hm
    · cases hm
  · cases hm

/-- The conditions of a set whose elements the query writes out. -/
theorem setAlts_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data) {P : Program}
    {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec) {tenv : List TypeBinding}
    {ctx : List CVar} {bs : List Binding} {z : SmtTerm} {T A : Ty} {G : List SmtTerm} {full : Bool}
    (hc : CtxOk c.data O P c.names C CT M tenv ctx bs) (hz : AtTy c.data M z (.SetType A))
    (hG : G ∈ setAlts c rec tenv ctx z T A) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C M full (.Env tenv bs) z (.SetType T) (.SetType A) := by
  unfold setAlts at hG
  split at hG
  · next p ts hp hts =>
    split at hG
    · next hok =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hTA, htt⟩ := hok
      have hTA := tyBeq_eq _ _ hTA
      subst hTA
      by_cases hg : ∃ g ∈ G, __smtx_model_eval M g = .Boolean true
      · exact .inl hg
      refine .inr ?_
      obtain ⟨hF, -, -⟩ := collPrim_frag (D := c.data) hp
      have hN : trT c.data (stripRefs T) ≠ .None ∧ smtNoReal (trT c.data (stripRefs T)) = true := by
        rcases (collPrim_spec hp).1 with h | h | ⟨_, _, h⟩ | h <;> rw [h] <;> simp [trT, smtNoReal]
      have hev := setTerms_eval hty hwf hN.1 z hts htt
      obtain ⟨w0, hw0, -⟩ := hz
      have hSE : SetEl c.data (stripRefs T) := by
        obtain ⟨_, _, rfl, -⟩ := hasV_set hw0
        simp only [HasV] at hw0
        exact hw0.2.1.2
      obtain ⟨w, hw, hwT, ht, hr⟩ := set_got (P := P) (K := c.names) (C := C) (tenv := tenv) (bs := bs)
        hO hTW hD hp hSE (us := ts.map (__smtx_model_eval M)) (fun u hu => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          obtain ⟨h1, h2⟩ := vals_ok hty hwf hN.1 htt _ hu
          obtain ⟨u, hu, huT, -⟩ := QBindTy.value_of_typeof hD (.base (collPrim_spec hp).1.base) hF
            hN.2 h2 h1
          obtain ⟨G', hG', hsub⟩ := allAlts_spec hG t ht
          rcases hrec _ _ _ _ _ _ _ _ hc ⟨u, huT, hu.symm⟩ hG' with ⟨g, hgG, hgt⟩ |
            ⟨v, w, he, hf, hT, hr⟩
          · exact absurd ⟨g, hsub hgG, hgt⟩ hg
          · cases vr_refPrim hO hTW hp hT hr
            exact ⟨v, ⟨hf rfl, hT⟩, he⟩)
      exact ⟨w, w, hev.trans hw, fun _ => hwT, ht, hr⟩
    · cases hG
  · cases hG

/-- One step of `build` is sound where the steps under it are. -/
theorem buildStep_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    (hOwn : OwnNames c.names C)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    {rec : Alts} (hrec : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec) :
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (buildStep c rec) := by
  intro full tenv ctx bs z T A G hc hz hG
  unfold buildStep at hG
  split at hG
  · -- an integer
    obtain ⟨w, hw, he⟩ := hz
    cases w <;> try no_hasV hw
    exact .inr ⟨_, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr rfl, .prim rfl⟩
  · -- a Boolean
    obtain ⟨w, hw, he⟩ := hz
    cases w <;> try no_hasV hw
    exact .inr ⟨_, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr rfl, .prim rfl⟩
  · -- a bit-vector
    split at hG
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨w, hw, he⟩ := hz
      cases w <;> try no_hasV hw
      refine .inr ⟨_, _, he, fun _ => hw, (has_type_prim hO hTW (by simp)).mpr ?_, .prim rfl⟩
      simp only [HasV] at hw
      obtain ⟨rfl, rfl, h1, h2, h3⟩ := hw
      simp [prim_has_type, pow2_eq (Int.le_of_lt h1), h2, h3]
    · cases hG
  · -- a refinement
    next y U p =>
    simp only at hG
    split at hG
    · next ts hts =>
      obtain ⟨qs, hqs, hts⟩ := Option.bind_eq_some_iff.mp hts
      obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG
      rcases hrec _ _ _ _ _ _ _ _ hc hz hG1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
      have hc' : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv
          (⟨y, .any, U, A, z⟩ :: ctx) (.Binding y v :: bs) :=
        ⟨rfl, ⟨w, he, hf rfl, ⟨hT, hr⟩, hr⟩, hc⟩
      rcases negs_ok hO hfk 32 hqs (ctxK_ok hO hTW hc')
          (fun h => by simpa [env_types] using h) with ⟨m, hm⟩ | ⟨q, hq, m, hm⟩
      · exact .inr ⟨v, w, he, fun _ => hf rfl,
          (has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hr⟩
      · obtain ⟨l, hl, hsub⟩ := allSome_spec hts q hq
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact .inl ⟨t, List.mem_append_right _ (hsub (List.mem_singleton_self _)),
          hpr tenv _ _ _ hc' ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩
    · cases hG
  · -- a type parameter
    next x =>
    split at hG
    · next y U uenv hl =>
      rcases hrec _ uenv [] [] _ _ _ _ trivial hz hG with h | ⟨v, w, he, hf, hT, hr⟩
      · exact .inl h
      · exact .inr ⟨v, w, he, hf, (has_type_tparam_bound hO hTW (env := .Env _ _) hl).mpr hT, hr⟩
    · cases hG
  · -- a tuple
    next Ts As =>
    split at hG
    · next s dd hTT =>
      split at hG
      · next hn =>
        obtain ⟨w, hw, he⟩ := hz
        obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
        rcases fieldAlts_ok hO hTW hrec hc (bs' := bs) (fun _ _ _ _ _ => rfl) hvs
          (tuple_fields hD he hw hTT) hG with h | ⟨vs, ws', hp, hrs, hes, hfs⟩
        · exact .inl h
        · refine .inr ⟨.TupleV vs, .TupleV ws', ?_, fun h => ?_, ?_, .tuple hrs⟩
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
    · next s dd hTT =>
      obtain ⟨w, hw, he⟩ := hz
      obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
      rcases fieldAlts_ok hO hTW hrec hc (bs' := bs) (fun _ _ _ _ _ => rfl) hvs
        (tuple_fields hD he hw hTT) hG with h | ⟨vs, ws', hp, hrs, hes, hfs⟩
      · exact .inl h
      · refine .inr ⟨.TupleV vs, .TupleV ws', ?_, fun h => ?_, ?_, .tuple hrs⟩
        · rw [he, trV_tuple_congr hes]
        · exact hasV_tuple_of (hasV_fragTy hw) (hfs h)
        · exact (has_type_sigma hO hTW).mpr ⟨vs, rfl, sigmaTyped_of_params hO hTW hp⟩
    · cases hG
  · -- a datatype
    exact adtAlts_ok hO hTW hD hOwn hrec hz hG
  · -- a set
    exact setAlts_ok hO hTW hty hwf hD hrec hc hz hG
  · cases hG

/-- What `build` gives is sound at every depth. -/
theorem build_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    (hOwn : OwnNames c.names C)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) :
    ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (build c n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  | n + 1 => by
    intro full tenv ctx bs z T A L hc hz hL0
    rcases List.mem_append.mp hL0 with hL | hL
    · split at hL
      · cases hL
      · next hf =>
        rw [Bool.not_eq_true] at hf
        subst hf
        exact symAlts_ok hO hTW hG hle hcalls hz hL
    · exact buildStep_ok hO hTW hty hwf hD hOwn hfk hpr (build_ok hty hwf hD hOwn hfk hpr hG hle hcalls n) _ _ _ _ _ _ _ _ hc hz hL


/-- The clauses that conclude typings hold in the models where the typing symbols of the query are
those of its types: for every type and every term of the sort of the parameter of its symbol. -/
theorem buildClauses_sound (hty : LogosTyping) (hwf : model_wf M) (hS : SigOk c.data c.sigs)
    (hOwn : OwnNames c.names C)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hallC : ∀ T, c.allC T = true → CF T = C)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (n : Nat) (ks : List SmtTerm) :
    ∀ t ∈ buildClauses c n ks, __smtx_model_eval M t = .Boolean true :=
  altsClauses_sound hty hwf hS (buildStep_ok hO hTW hty hwf hS.data hOwn hfk hpr
    (build_ok hO hTW hty hwf hS.data hOwn hfk hpr hG hle hcalls n)) hG hallC hcalls ks

end
end Sound

end Inox.TypedTerms
