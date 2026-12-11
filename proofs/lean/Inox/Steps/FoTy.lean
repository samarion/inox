/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Drop

/-!
# Types of first-order values

The steps that lift, merge or drop parameters of quantifiers move the typing of their values from
one quantifier to another, in other environments. For that, the typing of a value of a type of
`foTy` is well-founded (`fo_wf`) and doesn't read the values of the variables (`fo_ext`): the
types are those of primitive values, tuples, sets, bags and maps of them, and the sorts of `G`.
The sorts of `G` have no invariant, and their fields are of these types, where they may also be
the type parameters of the sort (`GoodSorts`): those are bound to the type arguments of the sort,
in the environment of the types of the value, and the typing of the value of a type parameter is
that of its type there. The types of the parameters of a quantifier have no type parameter
(`foPs`), so that the types that bind type parameters in the environment don't matter.

`goodG` computes the sorts of a program that are of `GoodSorts`: those without an invariant
whose fields are of these types, until each one's are.
-/

namespace Inox.Steps.FoTy

open Inox.Semantics

mutual
/-- The types of first-order values whose sorts are those of `G`, with type parameters where
`o`. -/
def foTy (G : List Id) (o : Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter _ => o
  | .TupleType ts => foTys G o ts
  | .SetType u => foTy G o u
  | .BagType u => foTy G o u
  | .MapType u w => foTy G o u && foTy G o w
  | .ADTType s args => G.contains s && foTys G o args
  | _ => false

/-- Types of `foTy`. -/
def foTys (G : List Id) (o : Bool) : List Ty → Bool
  | [] => true
  | t :: ts => foTy G o t && foTys G o ts
end

/-- Parameters of types of `foTy`, without type parameters. -/
def foPs (G : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => foTy G false t && foPs G ps

/-- The sorts `G` have no invariant, and the fields of their constructors are of `foTy`, with the
type parameters of the sorts. -/
def GoodSorts (G : List Id) : Program → Prop
  | .Program _ cs ss _ _ _ =>
    (∀ s ∈ G, ∀ s' tps inv eq, lookup_sort ss s = .Ok (.Sort s' tps inv eq) → inv = none) ∧
    (∀ c c' s fields, lookup_ctor cs c = .Ok (.Constructor c' s fields) → s ∈ G →
      ∀ x t, Param.Param x t ∈ fields → foTy G true t = true)

/-- Whether the sorts `G` are of `GoodSorts`. -/
def fieldsOk (G : List Id) (fields : List Param) : Bool :=
  fields.all fun p => match p with | .Param _ t => foTy G true t

def sortOk (G : List Id) (k : ADTSort) : Bool :=
  match k with | .Sort s _ inv _ => !G.contains s || inv.isNone

def ctorOk (G : List Id) (k : Constructor) : Bool :=
  match k with | .Constructor _ s fields => !G.contains s || fieldsOk G fields

def sortsOk (G : List Id) (cs : List Constructor) (ss : List ADTSort) : Bool :=
  ss.all (sortOk G) && cs.all (ctorOk G)

/-- The sorts of `G` whose constructors have fields of `foTy` of `G`. -/
def prune (cs : List Constructor) (G : List Id) : List Id :=
  G.filter fun s => cs.all fun k => match k with
    | .Constructor _ s2 fields => s2 != s || fieldsOk G fields

/-- The sorts of the program that are of `GoodSorts`. -/
def goodG (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let G0 := ss.filterMap fun k => match k with
    | .Sort s _ inv _ => if inv.isNone then some s else none
  let G := Nat.repeat (prune cs) (ss.length + 1) G0
  if sortsOk G cs ss then G else []

theorem goodG_ok (cs : List Constructor) (ss : List ADTSort) : sortsOk (goodG cs ss) cs ss = true := by
  unfold goodG
  dsimp only
  split
  · assumption
  · simp [sortsOk, sortOk, ctorOk]

theorem lookup_sort_mem : ∀ {ss : List ADTSort} {s : Id} {k : ADTSort},
    lookup_sort ss s = .Ok k → k ∈ ss ∧ ∃ tps inv eq, k = .Sort s tps inv eq
  | [], _, _, h => by simp [lookup_sort] at h
  | .Sort t tps inv eq :: rest, s, k, h => by
    simp only [lookup_sort] at h
    split at h
    · next hst => cases h; subst hst; exact ⟨by simp, _, _, _, rfl⟩
    · obtain ⟨h1, h2⟩ := lookup_sort_mem h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: rest, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

theorem sortsOk_sound {G : List Id} {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
    (h : sortsOk G cs ss = true) : GoodSorts G (.Program fns cs ss is eq ft) := by
  simp only [sortsOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, hc⟩ := h
  refine ⟨fun s hsG s' tps inv eq hl => ?_, fun c c' s fields hl hsG x t hx => ?_⟩
  · obtain ⟨hm, _, _, _, he⟩ := lookup_sort_mem hl
    cases he
    have := hs _ hm
    simp only [sortOk, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | h1
    · simp [hsG] at h1
    · simpa using h1
  · have := hc _ (lookup_ctor_mem hl)
    simp only [ctorOk, fieldsOk, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at this
    rcases this with h1 | h1
    · simp [hsG] at h1
    · exact h1 _ hx

theorem goodG_sound (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (is : List Interpretation) (eq : FunctionEquality) (ft : FunctionTypes) :
    GoodSorts (goodG cs ss) (.Program fns cs ss is eq ft) :=
  sortsOk_sound (goodG_ok cs ss)

/-! ## Environments of types -/

/-- The type parameters are bound to types of `foTy`: without type parameters, in any
environment, or with them, in an environment of `GoodEnv`. -/
inductive GoodEnv (G : List Id) : List TypeBinding → Prop where
  | nil : GoodEnv G []
  | closed {x : Id} {u : Ty} {uenv rest : List TypeBinding} (hu : foTy G false u = true)
      (hr : GoodEnv G rest) : GoodEnv G (.TypeBinding x u uenv :: rest)
  | opn {x : Id} {u : Ty} {uenv rest : List TypeBinding} (hu : foTy G true u = true)
      (he : GoodEnv G uenv) (hr : GoodEnv G rest) : GoodEnv G (.TypeBinding x u uenv :: rest)

/-- `T` is of `foTy` and its type parameters are bound in `tenv` as `GoodEnv` says. -/
def FoAt (G : List Id) (tenv : List TypeBinding) (T : Ty) : Prop :=
  ∃ o, foTy G o T = true ∧ (o = true → GoodEnv G tenv)

theorem lookup_good {G : List Id} : ∀ {tenv : List TypeBinding} {a y : Id} {u : Ty}
    {uenv : List TypeBinding}, GoodEnv G tenv →
      lookup_type tenv a = some (.TypeBinding y u uenv) → FoAt G uenv u
  | [], _, _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, a, y, u, uenv, hg, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      cases hg with
      | closed hu _ => exact ⟨false, hu, fun h => by cases h⟩
      | opn hu he _ => exact ⟨true, hu, fun _ => he⟩
    · cases hg with
      | closed _ hr => exact lookup_good hr h
      | opn _ _ hr => exact lookup_good hr h

theorem bind_good {G : List Id} {o : Bool} {tenv : List TypeBinding}
    (he : o = true → GoodEnv G tenv) :
    ∀ (tps : List Id) (args : List Ty), foTys G o args = true →
      GoodEnv G (bind_types tps args tenv)
  | [], _, _ => by simp [bind_types]; exact .nil
  | _ :: _, [], _ => by simp [bind_types]; exact .nil
  | a :: tps, t :: args, h => by
    simp only [foTys, Bool.and_eq_true] at h
    simp only [bind_types]
    cases o with
    | false => exact .closed h.1 (bind_good he tps args h.2)
    | true => exact .opn h.1 (he rfl) (bind_good he tps args h.2)

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
      sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp +arith
    · have := lookup_type_size h
      simp +arith only [List.cons.sizeOf_spec] at *
      omega

/-! ## Well-foundedness -/

section
variable {O : Oracle} {G : List Id}

theorem foTys_mem : ∀ {o : Bool} {ts : List Ty}, foTys G o ts = true → ∀ t ∈ ts, foTy G o t = true
  | _, [], _, _, h => by simp at h
  | _, t :: ts, h, u, hu => by
    simp only [foTys, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact foTys_mem h.2 u hu

theorem fo_wf_k {Q : Program} (hG : GoodSorts G Q) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) (tenv : List TypeBinding),
      sizeOf tenv ≤ n → ∀ (vars : List Binding) (T : Ty), FoAt G tenv T →
        O.WF (.has_type Q (.Env tenv vars) v T) := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro tenv htn vars T hT
  obtain ⟨o, hT, he⟩ := hT
  -- a value smaller than `v`, of a type of `foTy` with the same `o`
  have sub : ∀ w, sizeOf w < sz → ∀ u, foTy G o u = true →
      O.WF (.has_type Q (.Env tenv vars) w u) := fun w hw u hu =>
    ihs (sizeOf w) hw w (Nat.le_refl _) (sizeOf tenv) tenv (Nat.le_refl _) vars u ⟨o, hu, he⟩
  cases T
  case TypeParameter a =>
    cases o with
    | false => simp [foTy] at hT
    | true =>
    cases hl : lookup_type tenv a with
    | none => exact Oracle.WF.intro fun qa hqa => by simp only [Oracle.rhsWith, env_types, hl]
    | some b =>
      cases b with
      | TypeBinding y u uenv =>
      have hs := lookup_type_size hl
      have w := ihn (sizeOf uenv) (by omega) uenv (Nat.le_refl _) [] u (lookup_good (he rfl) hl)
      exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith, env_types, hl]
        rw [w.agree hqa Oracle.consistent_detAnswer]
  case TupleType ts =>
    cases v
    case TupleV vs =>
      have hts : foTys G o ts = true := by simpa [foTy] using hT
      have hall : ∀ (ws : List Value) (us : List Ty), (∀ w ∈ ws, sizeOf w < sz) →
          foTys G o us = true → O.WF (.have_types Q (.Env tenv vars) ws us) := by
        intro ws
        induction ws with
        | nil => intro us _ _; cases us <;> wf_leaf
        | cons w ws ih =>
          intro us hws hus
          cases us with
          | nil => wf_leaf
          | cons u us =>
            simp only [foTys, Bool.and_eq_true] at hus
            exact Oracle.WF.have_types_cons (sub w (hws w (by simp)) u hus.1)
              (ih us (fun w' hw' => hws w' (by simp [hw'])) hus.2)
      have w := hall vs ts (fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega) hts
      wf_of [w]
    all_goals wf_leaf
  case SetType u =>
    cases v
    case SetV b xs =>
      have hu : foTy G o u = true := by simpa [foTy] using hT
      have hall : ∀ (ws : List Value), (∀ w ∈ ws, sizeOf w < sz) →
          O.WF (.all_have_type Q (.Env tenv vars) ws u) := by
        intro ws
        induction ws with
        | nil => intro _; wf_leaf
        | cons w ws ih =>
          intro hws
          have w1 := sub w (hws w (by simp)) u hu
          have w2 := ih (fun w' hw' => hws w' (by simp [hw']))
          wf_of [w1, w2]
      have w := hall xs (fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega)
      wf_of [w]
    all_goals wf_leaf
  case BagType u =>
    cases v
    case BagV b xs =>
      have hu : foTy G o u = true := by simpa [foTy] using hT
      have hall : ∀ (ws : List BagEntry), (∀ w m, BagEntry.BagEntry w m ∈ ws → sizeOf w < sz) →
          O.WF (.bag_has_type Q (.Env tenv vars) ws u) := by
        intro ws
        induction ws with
        | nil => intro _; wf_leaf
        | cons e ws ih =>
          intro hws
          cases e with
          | BagEntry w m =>
          have w1 := sub w (hws w m (by simp)) u hu
          have w2 := ih (fun w' m' hw' => hws w' m' (by simp [hw']))
          wf_of [w1, w2]
      have w := hall xs (fun w m hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.BagV.sizeOf_spec] at hv
        simp only [BagEntry.BagEntry.sizeOf_spec] at this
        omega)
      wf_of [w]
    all_goals wf_leaf
  case MapType u t =>
    cases v
    case MapV kt vt xs d =>
      have hu : foTy G o u = true ∧ foTy G o t = true := by simpa [foTy] using hT
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have hall : ∀ (ws : List MapEntry),
          (∀ k w, MapEntry.MapEntry k w ∈ ws → sizeOf k < sz ∧ sizeOf w < sz) →
          O.WF (.map_has_type Q (.Env tenv vars) ws u t) := by
        intro ws
        induction ws with
        | nil => intro _; wf_leaf
        | cons e ws ih =>
          intro hws
          cases e with
          | MapEntry k w =>
          have w1 := sub k (hws k w (by simp)).1 u hu.1
          have w2 := sub w (hws k w (by simp)).2 t hu.2
          have w3 := ih (fun k' w' hw' => hws k' w' (by simp [hw']))
          wf_of [w1, w2, w3]
      have wd := sub d hsz.1 t hu.2
      have wm := hall xs hsz.2
      wf_of [wd, wm]
    all_goals wf_leaf
  case ADTType s args =>
    cases v
    case ADTV c vtps vs =>
      have hs : s ∈ G ∧ foTys G o args = true := by simpa [foTy] using hT
      have hE := bind_good he
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      have hfields : ∀ (E : List TypeBinding), GoodEnv G E → ∀ (ws : List Value)
          (fs : List Param) (vars0 : List Binding), (∀ w ∈ ws, sizeOf w < sz) →
          (∀ x t, Param.Param x t ∈ fs → foTy G true t = true) →
          O.WF (.params_have_types Q (.Env E vars0) ws fs) := by
        intro E hE ws
        induction ws with
        | nil => intro fs _ _ _; cases fs <;> wf_leaf
        | cons w ws ih =>
          intro fs vars0 hws hfs
          cases fs with
          | nil => wf_leaf
          | cons p fs =>
            cases p with
            | Param x t =>
            exact Oracle.WF.params_cons
              (ihs (sizeOf w) (hws w (by simp)) w (Nat.le_refl _) (sizeOf E) E (Nat.le_refl _)
                vars0 t ⟨true, hfs x t (by simp), fun _ => hE⟩)
              (ih fs (.Binding x w :: vars0) (fun w' hw' => hws w' (by simp [hw']))
                (fun x' t' h' => hfs x' t' (by simp [h'])))
      cases Q with
      | Program fns cs ss is eqs ft =>
      obtain ⟨hinv, hctor⟩ := hG
      refine wf_adt fun c1 s2 fields s3 tparams inv eqf hc hs' hss _ => ?_
      subst hss
      have hi := hinv s hs.1 _ _ _ _ hs'
      subst hi
      obtain ⟨β, hβ⟩ := hfields _ (hE tparams args hs.2) vs fields [] hsz
        (hctor c c1 s fields hc hs.1)
      exact ⟨β, hβ, fun _ f hf => by cases hf⟩
    all_goals wf_leaf
  all_goals first | wf_leaf | (simp [foTy] at hT)

/-- The typing of a value of a type of `foTy` is well-founded. -/
theorem fo_wf {Q : Program} (hG : GoodSorts G Q) {tenv : List TypeBinding} {T : Ty}
    (hT : FoAt G tenv T) (vars : List Binding) (v : Value) :
    O.WF (.has_type Q (.Env tenv vars) v T) :=
  fo_wf_k hG _ v (Nat.le_refl _) _ tenv (Nat.le_refl _) vars T hT

/-- The typing of a value of a type of `foTy` without type parameters is well-founded. -/
theorem closed_wf {Q : Program} (hG : GoodSorts G Q) {T : Ty} (hT : foTy G false T = true)
    (env : Env) (v : Value) : O.WF (.has_type Q env v T) := by
  cases env with
  | Env tenv vars => exact fo_wf hG ⟨false, hT, fun h => by cases h⟩ vars v

/-- The typing of values of parameters of `foPs` is well-founded. -/
theorem foPs_wf {Q : Program} (hG : GoodSorts G Q) :
    ∀ (ps : List Param), foPs G ps = true → ∀ env vs, O.WF (.params_have_types Q env vs ps)
  | [], _, env, vs => by cases vs <;> wf_leaf
  | .Param x t :: ps, h, env, vs => by
    simp only [foPs, Bool.and_eq_true] at h
    cases vs with
    | nil => wf_leaf
    | cons v rest =>
      exact Oracle.WF.params_cons (closed_wf hG h.1 env v) (foPs_wf hG ps h.2 _ rest)

/-- The typings of lists of values of types of `foTy` are well-founded. -/
theorem tys_wf {Q : Program} (hG : GoodSorts G Q) {o : Bool} {tenv : List TypeBinding}
    (he : o = true → GoodEnv G tenv) (vars : List Binding) :
    ∀ (ws : List Value) (us : List Ty), foTys G o us = true →
      O.WF (.have_types Q (.Env tenv vars) ws us)
  | [], us, _ => by cases us <;> wf_leaf
  | _ :: _, [], _ => by wf_leaf
  | w :: ws, u :: us, h => by
    simp only [foTys, Bool.and_eq_true] at h
    exact Oracle.WF.have_types_cons (fo_wf hG ⟨o, h.1, he⟩ vars w) (tys_wf hG he vars ws us h.2)

theorem all_wf {Q : Program} (hG : GoodSorts G Q) {o : Bool} {tenv : List TypeBinding}
    (he : o = true → GoodEnv G tenv) (vars : List Binding) {u : Ty} (hu : foTy G o u = true) :
    ∀ (ws : List Value), O.WF (.all_have_type Q (.Env tenv vars) ws u)
  | [] => by wf_leaf
  | w :: ws => by
    have w1 := fo_wf (O := O) hG ⟨o, hu, he⟩ vars w
    have w2 := all_wf hG he vars hu ws
    wf_of [w1, w2]

theorem bag_wf {Q : Program} (hG : GoodSorts G Q) {o : Bool} {tenv : List TypeBinding}
    (he : o = true → GoodEnv G tenv) (vars : List Binding) {u : Ty} (hu : foTy G o u = true) :
    ∀ (ws : List BagEntry), O.WF (.bag_has_type Q (.Env tenv vars) ws u)
  | [] => by wf_leaf
  | .BagEntry w _ :: ws => by
    have w1 := fo_wf (O := O) hG ⟨o, hu, he⟩ vars w
    have w2 := bag_wf hG he vars hu ws
    wf_of [w1, w2]

theorem map_wf {Q : Program} (hG : GoodSorts G Q) {o : Bool} {tenv : List TypeBinding}
    (he : o = true → GoodEnv G tenv) (vars : List Binding) {u t : Ty} (hu : foTy G o u = true)
    (ht : foTy G o t = true) :
    ∀ (ws : List MapEntry), O.WF (.map_has_type Q (.Env tenv vars) ws u t)
  | [] => by wf_leaf
  | .MapEntry k w :: ws => by
    have w1 := fo_wf (O := O) hG ⟨o, hu, he⟩ vars k
    have w2 := fo_wf (O := O) hG ⟨o, ht, he⟩ vars w
    have w3 := map_wf hG he vars hu ht ws
    wf_of [w1, w2, w3]

/-! ## The typing doesn't read the variables -/

theorem fo_ext_k (hO : O.Sound) {P : Program} (hG : GoodSorts G P) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (tenv : List TypeBinding)
      (vars vars' : List Binding) (T : Ty), FoAt G tenv T →
        O.has_type P (.Env tenv vars) v T = O.has_type P (.Env tenv vars') v T := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv tenv vars vars' T hT
  have hT' := hT
  obtain ⟨o, hT, he⟩ := hT
  have sub : ∀ w, sizeOf w < sz → ∀ u, foTy G o u = true →
      O.has_type P (.Env tenv vars) w u = O.has_type P (.Env tenv vars') w u :=
    fun w hw u hu => ihs (sizeOf w) hw w (Nat.le_refl _) tenv vars vars' u ⟨o, hu, he⟩
  rw [hO.has_type _ _ _ _ (fo_wf hG hT' vars v), hO.has_type _ _ _ _ (fo_wf hG hT' vars' v)]
  cases T
  case TupleType ts =>
    cases v
    case TupleV vs =>
      have hts : foTys G o ts = true := by simpa [foTy] using hT
      have hall : ∀ (ws : List Value) (us : List Ty), (∀ w ∈ ws, sizeOf w < sz) →
          foTys G o us = true →
          O.have_types P (.Env tenv vars) ws us = O.have_types P (.Env tenv vars') ws us := by
        intro ws us hws hus
        rw [hO.have_types _ _ _ _ (tys_wf hG he vars ws us hus),
          hO.have_types _ _ _ _ (tys_wf hG he vars' ws us hus)]
        induction ws generalizing us with
        | nil => rfl
        | cons w ws ih =>
          cases us with
          | nil => rfl
          | cons u us =>
            simp only [foTys, Bool.and_eq_true] at hus
            simp only []
            rw [sub w (hws w (by simp)) u hus.1]
            congr 1
            have hws' : ∀ w' ∈ ws, sizeOf w' < sz := fun w' hw' => hws w' (by simp [hw'])
            rw [hO.have_types _ _ _ _ (tys_wf hG he vars ws us hus.2),
              hO.have_types _ _ _ _ (tys_wf hG he vars' ws us hus.2)]
            exact ih us hws' hus.2
      exact hall vs ts (fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega) hts
    all_goals rfl
  case SetType u =>
    cases v
    case SetV b xs =>
      have hu : foTy G o u = true := by simpa [foTy] using hT
      have hall : ∀ (ws : List Value), (∀ w ∈ ws, sizeOf w < sz) →
          O.all_have_type P (.Env tenv vars) ws u = O.all_have_type P (.Env tenv vars') ws u := by
        intro ws hws
        induction ws with
        | nil => rw [hO.all_have_type _ _ _ _ (by wf_leaf), hO.all_have_type _ _ _ _ (by wf_leaf)]
        | cons w ws ih =>
          rw [hO.all_have_type _ _ _ _ (all_wf hG he vars hu _),
            hO.all_have_type _ _ _ _ (all_wf hG he vars' hu _)]
          simp only []
          rw [sub w (hws w (by simp)) u hu, ih (fun w' hw' => hws w' (by simp [hw']))]
      simp only []
      rw [hall xs (fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega)]
    all_goals rfl
  case BagType u =>
    cases v
    case BagV b xs =>
      have hu : foTy G o u = true := by simpa [foTy] using hT
      have hall : ∀ (ws : List BagEntry), (∀ w m, BagEntry.BagEntry w m ∈ ws → sizeOf w < sz) →
          O.bag_has_type P (.Env tenv vars) ws u = O.bag_has_type P (.Env tenv vars') ws u := by
        intro ws hws
        induction ws with
        | nil => rw [hO.bag_has_type _ _ _ _ (by wf_leaf), hO.bag_has_type _ _ _ _ (by wf_leaf)]
        | cons e ws ih =>
          cases e with
          | BagEntry w m =>
          rw [hO.bag_has_type _ _ _ _ (bag_wf hG he vars hu _),
            hO.bag_has_type _ _ _ _ (bag_wf hG he vars' hu _)]
          simp only []
          rw [sub w (hws w m (by simp)) u hu, ih (fun w' m' hw' => hws w' m' (by simp [hw']))]
      simp only []
      rw [hall xs (fun w m hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.BagV.sizeOf_spec] at hv
        simp only [BagEntry.BagEntry.sizeOf_spec] at this
        omega)]
    all_goals rfl
  case MapType u t =>
    cases v
    case MapV kt vt xs d =>
      have hu : foTy G o u = true ∧ foTy G o t = true := by simpa [foTy] using hT
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have hall : ∀ (ws : List MapEntry),
          (∀ k w, MapEntry.MapEntry k w ∈ ws → sizeOf k < sz ∧ sizeOf w < sz) →
          O.map_has_type P (.Env tenv vars) ws u t = O.map_has_type P (.Env tenv vars') ws u t := by
        intro ws hws
        induction ws with
        | nil => rw [hO.map_has_type _ _ _ _ _ (by wf_leaf), hO.map_has_type _ _ _ _ _ (by wf_leaf)]
        | cons e ws ih =>
          cases e with
          | MapEntry k w =>
          rw [hO.map_has_type _ _ _ _ _ (map_wf hG he vars hu.1 hu.2 _),
            hO.map_has_type _ _ _ _ _ (map_wf hG he vars' hu.1 hu.2 _)]
          simp only []
          rw [sub k (hws k w (by simp)).1 u hu.1, sub w (hws k w (by simp)).2 t hu.2,
            ih (fun k' w' hw' => hws k' w' (by simp [hw']))]
      simp only []
      rw [sub d hsz.1 t hu.2, hall xs hsz.2]
    all_goals rfl
  all_goals first | rfl | (simp [foTy] at hT)

/-- The typing of a value of a type of `foTy` without type parameters is the same in
environments with the same types. -/
theorem closed_ext (hO : O.Sound) {P : Program} (hG : GoodSorts G P) {T : Ty}
    (hT : foTy G false T = true) {env env' : Env} (he : env_types env = env_types env')
    (v : Value) : O.has_type P env v T = O.has_type P env' v T := by
  cases env with
  | Env tenv vars =>
  cases env' with
  | Env tenv' vars' =>
  simp only [env_types] at he
  subst he
  exact fo_ext_k hO hG _ v (Nat.le_refl _) tenv vars vars' T ⟨false, hT, fun h => by cases h⟩

/-- The typing of values of parameters of `foPs` is the same in environments with the same
types. -/
theorem foPs_ext (hO : O.Sound) {P : Program} (hG : GoodSorts G P) :
    ∀ (ps : List Param), foPs G ps = true → ∀ (env env' : Env), env_types env = env_types env' →
      ∀ vs, O.params_have_types P env vs ps = O.params_have_types P env' vs ps
  | [], _, env, env', _, vs => by
    rw [hO.params_have_types _ _ _ _ (by cases vs <;> wf_leaf),
      hO.params_have_types _ _ _ _ (by cases vs <;> wf_leaf)]
  | .Param x t :: ps, h, env, env', he, vs => by
    have h' := h
    simp only [foPs, Bool.and_eq_true] at h'
    rw [hO.params_have_types _ _ _ _ (foPs_wf hG _ h env vs),
      hO.params_have_types _ _ _ _ (foPs_wf hG _ h env' vs)]
    cases vs with
    | nil => rfl
    | cons v rest =>
      simp only []
      rw [closed_ext hO hG h'.1 he v, foPs_ext hO hG ps h'.2 (env_bind env x v) (env_bind env' x v)
        (by cases env; cases env'; simpa [env_bind, env_types] using he) rest]

end

/-! ## Types with values

The steps that drop or lift parameters of quantifiers need their types to have values: those of
`Drop.inhab`, and those of `inhTy`, which builds a value of a type of the sorts of `G`, from a
constructor whose fields have values, where the type parameters of the sort that the fields read
have values. -/

/-- The sorts of a program and those of `GoodSorts` among them. -/
structure Sig where
  cs : List Constructor
  ss : List ADTSort
  G : List Id

/-- The program has the sorts of `S`, and those of `S.G` are of `GoodSorts`. -/
def Sig.Good (S : Sig) (P : Program) : Prop :=
  (∃ fns is eq ft, P = .Program fns S.cs S.ss is eq ft) ∧ GoodSorts S.G P

theorem Sig.good_of (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (is : List Interpretation) (eq : FunctionEquality) (ft : FunctionTypes) {G : List Id}
    (hG : GoodSorts G (.Program fns cs ss is eq ft)) :
    (Sig.mk cs ss G).Good (.Program fns cs ss is eq ft) :=
  ⟨⟨fns, is, eq, ft, rfl⟩, hG⟩

/-- Whether the type `T` has values, where the type parameters `B` do, with `n` levels of
sorts. -/
def inhTy (S : Sig) : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, B, T =>
    match T with
    | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
    | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
    | .TypeParameter a => B.contains a
    | .TupleType ts => ts.all (inhTy S n B)
    | .SetType _ | .BagType _ => true
    | .MapType _ w => inhTy S n B w
    | .ADTType s args =>
      S.G.contains s &&
        match lookup_sort S.ss s with
        | .Ok (.Sort _ tparams _ _) =>
          S.cs.any fun k => match k with
            | .Constructor c _ _ =>
              match lookup_ctor S.cs c with
              | .Ok (.Constructor _ s2 fields) =>
                s2 == s && fields.all fun p => match p with
                  | .Param _ t => inhTy S n
                      (tparams.filter fun a => ((tparams.zip args).lookup a).any (inhTy S n B)) t
              | _ => false
        | _ => false
    | _ => false

/-- The types of the parameters have values. -/
def inh (S : Sig) (ps : List Param) : Bool :=
  ps.all fun p => match p with
    | .Param _ T => (Simplified.witness T).isSome || inhTy S 64 [] T

theorem lookup_bind_zip (tenv : List TypeBinding) : ∀ (tps : List Id) (args : List Ty) (a : Id)
    (t : Ty), (tps.zip args).lookup a = some t →
      lookup_type (bind_types tps args tenv) a = some (.TypeBinding a t tenv)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b :: tps, u :: args, a, t, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    simp only [bind_types, lookup_type]
    by_cases hab : a = b
    · subst hab
      simp at h
      simp [h]
    · have : (a == b) = false := by simpa using hab
      simp only [this] at h
      simp only [hab, ↓reduceDIte]
      exact lookup_bind_zip tenv tps args a t h

section
variable {O : Oracle}

/-- The type parameters `B` are bound in `tenv` to types that have values. -/
def InhEnv (O : Oracle) (P : Program) (B : List Id) (tenv : List TypeBinding) : Prop :=
  ∀ a ∈ B, ∃ y u uenv v, lookup_type tenv a = some (.TypeBinding y u uenv) ∧
    O.Det (.has_type P (.Env uenv []) v u) true

theorem gcd_zero_one : gcd 0 1 = 1 := by
  rw [gcd]; simp only [show (1 : Int) ≠ 0 by decide, ↓reduceDIte, Int.zero_emod]; rw [gcd]; simp

theorem prim_det {P : Program} {env : Env} {v : Value} {T : Ty}
    (h : prim_has_type v T = true)
    (hT : ∀ qa, O.rhsWith qa (.has_type P env v T) = prim_has_type v T) :
    O.Det (.has_type P env v T) true :=
  Oracle.Det.leaf fun qa _ => by rw [hT qa, h]

/-- A type of `inhTy` has a value. -/
theorem inhTy_val (hO : O.Sound) {S : Sig} {P : Program} (hS : S.Good P) :
    ∀ (n : Nat) (B : List Id) (T : Ty), inhTy S n B T = true → ∀ (tenv : List TypeBinding)
      (vars : List Binding), InhEnv O P B tenv →
        ∃ v, O.Det (.has_type P (.Env tenv vars) v T) true
  | 0, _, _, h, _, _, _ => by simp [inhTy] at h
  | n + 1, B, T, h, tenv, vars, hB => by
    cases T
    case IntegerType => exact ⟨.IntV 0, prim_det rfl fun _ => rfl⟩
    case BooleanType => exact ⟨.BoolV true, prim_det rfl fun _ => rfl⟩
    case UnitType => exact ⟨.UnitV, prim_det rfl fun _ => rfl⟩
    case CharType => exact ⟨.CharV 0, prim_det (by decide) fun _ => rfl⟩
    case RealType =>
      exact ⟨.RealV 0 1, prim_det (by simp [prim_has_type, abs, gcd_zero_one]) fun _ => rfl⟩
    case StringType => exact ⟨.StringV [], prim_det rfl fun _ => rfl⟩
    case BVType sg w =>
      exact ⟨.BVV sg w 0, prim_det (by simp [prim_has_type, Drop.pow2_pos]) fun _ => rfl⟩
    case FPType e sg => exact ⟨_, Drop.fp_typed hO e sg _⟩
    case RoundingModeType =>
      exact ⟨.RoundingModeV .RNE, prim_det rfl fun _ => rfl⟩
    case TypeParameter a =>
      have ha : a ∈ B := by simpa [inhTy] using h
      obtain ⟨y, u, uenv, v, hl, hv⟩ := hB a ha
      exact ⟨v, Oracle.Det.tparam (env := .Env tenv vars) hl hv⟩
    case TupleType ts =>
      have hts : ∀ t ∈ ts, inhTy S n B t = true := by simpa [inhTy] using h
      have hall : ∀ us : List Ty, (∀ t ∈ us, inhTy S n B t = true) →
          ∃ vs, O.Det (.have_types P (.Env tenv vars) vs us) true := by
        intro us hus
        induction us with
        | nil => exact ⟨[], Oracle.Det.have_types_nil⟩
        | cons u us ih =>
          obtain ⟨v, hv⟩ := inhTy_val hO hS n B u (hus u (by simp)) tenv vars hB
          obtain ⟨vs, hvs⟩ := ih (fun t ht => hus t (by simp [ht]))
          exact ⟨v :: vs, Oracle.Det.have_types_cons hv hvs⟩
      obtain ⟨vs, hvs⟩ := hall ts hts
      exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
    case SetType u =>
      have hn : O.Det (.all_have_type P (.Env tenv vars) [] u) true := Oracle.Det.leaf fun _ _ => rfl
      exact ⟨.SetV u [], Oracle.Det.step fun qa hqa => by
        simp [Oracle.rhsWith, hqa _ _ hn, distinct_values]⟩
    case BagType u =>
      have hn : O.Det (.bag_has_type P (.Env tenv vars) [] u) true := Oracle.Det.leaf fun _ _ => rfl
      exact ⟨.BagV u [], Oracle.Det.step fun qa hqa => by
        simp [Oracle.rhsWith, hqa _ _ hn, distinct_values, bag_elems]⟩
    case MapType u w =>
      have hw : inhTy S n B w = true := by simpa [inhTy] using h
      obtain ⟨d, hd⟩ := inhTy_val hO hS n B w hw tenv vars hB
      have hn : O.Det (.map_has_type P (.Env tenv vars) [] u w) true := Oracle.Det.leaf fun _ _ => rfl
      exact ⟨.MapV u w [] d, Oracle.Det.step fun qa hqa => by
        simp [Oracle.rhsWith, hqa _ _ hn, hqa _ _ hd, distinct_values, map_keys]⟩
    case ADTType s args =>
      obtain ⟨⟨fns, is, eq, ft, hP⟩, hG⟩ := id hS
      subst hP
      simp only [inhTy, Bool.and_eq_true] at h
      obtain ⟨hsG, h⟩ := h
      have hsG : s ∈ S.G := by simpa using hsG
      split at h
      · next s3 tparams inv eqf hsort =>
        have hinv := hG.1 s hsG _ _ _ _ hsort
        subst hinv
        obtain ⟨k, hk, hc⟩ := List.any_eq_true.mp h
        cases k with
        | Constructor c c0 f0 =>
        simp only at hc
        split at hc
        · next c1 s2 fields hctor =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
          obtain ⟨hs2, hfs⟩ := hc
          subst hs2
          -- the type parameters that the fields may read have values
          have hE : InhEnv O (.Program fns S.cs S.ss is eq ft)
              (tparams.filter fun a => ((tparams.zip args).lookup a).any (inhTy S n B))
              (bind_types tparams args tenv) := by
            intro a ha
            obtain ⟨_, ha⟩ := List.mem_filter.mp ha
            cases hl : (tparams.zip args).lookup a with
            | none => simp [hl] at ha
            | some t =>
              simp only [hl, Option.any_some] at ha
              obtain ⟨v, hv⟩ := inhTy_val hO hS n B t ha tenv [] hB
              exact ⟨a, t, tenv, v, lookup_bind_zip tenv tparams args a t hl, hv⟩
          have hall : ∀ (fs : List Param) (vars0 : List Binding), (∀ p ∈ fs, (match p with
              | .Param _ t => inhTy S n (tparams.filter fun a =>
                  ((tparams.zip args).lookup a).any (inhTy S n B)) t) = true) →
              ∃ vs, O.Det (.params_have_types (.Program fns S.cs S.ss is eq ft)
                (.Env (bind_types tparams args tenv) vars0) vs fs) true := by
            intro fs
            induction fs with
            | nil => intro _ _; exact ⟨[], Oracle.Det.params_nil⟩
            | cons p fs ih =>
              intro vars0 hfs
              cases p with
              | Param x t =>
              obtain ⟨v, hv⟩ := inhTy_val hO hS n _ t (hfs (.Param x t) (by simp)) _ vars0 hE
              obtain ⟨vs, hvs⟩ := ih (.Binding x v :: vars0) (fun p hp => hfs p (by simp [hp]))
              exact ⟨v :: vs, Oracle.Det.params_cons hv hvs⟩
          obtain ⟨vs, hvs⟩ := hall fields [] hfs
          exact ⟨.ADTV c (erase_all (O.resolve_all tenv args)) vs,
            Oracle.Det.adt (env := .Env tenv vars) hctor hsort rfl hvs (fun _ hf => by cases hf)⟩
        · cases hc
      · cases h
    all_goals simp [inhTy] at h

/-- Parameters of `inh` have values of their types. -/
theorem inh_vals_det (hO : O.Sound) {S : Sig} {P : Program} (hS : S.Good P) :
    ∀ (ps : List Param), inh S ps = true → ∀ env, ∃ vs, O.Det (.params_have_types P env vs ps) true
  | [], _, env => ⟨[], Oracle.Det.params_nil⟩
  | .Param x T :: ps, h, env => by
    simp only [inh, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hT, hps⟩ := h
    obtain ⟨v, hv⟩ : ∃ v, O.Det (.has_type P env v T) true := by
      rcases Bool.or_eq_true_iff.mp hT with hw | hi
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw
        obtain ⟨v, _, hv⟩ := Simplified.witness_typed (P := P) hO hw 0 env
        exact ⟨v, hv env rfl⟩
      · cases env with
        | Env tenv vars => exact inhTy_val hO hS 64 [] T hi tenv vars (fun _ ha => by simp at ha)
    obtain ⟨vs, hvs⟩ := inh_vals_det hO hS ps (by simpa [inh] using hps) (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.params_cons hv hvs⟩

theorem inh_vals (hO : O.Sound) {S : Sig} {P : Program} (hS : S.Good P) (ps : List Param)
    (h : inh S ps = true) (env : Env) : ∃ vs, O.params_have_types P env vs ps = true :=
  let ⟨vs, hvs⟩ := inh_vals_det hO hS ps h env; ⟨vs, hO.det hvs⟩

end

end Inox.Steps.FoTy
