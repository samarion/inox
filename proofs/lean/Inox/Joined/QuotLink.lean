/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FirstOrder
import Inox.Joined.RepLow
import Inox.Joined.LinkModel
import Inox.Joined.ElemRep

/-!
# The link of inputs without lambdas, with any representatives

`firstOrderCheck` accepts a link of an input whose variables are scalars, datatypes, sets, maps and
functions, and that lowers no function value but by applying the variables: each constraint of the
query is one that a constraint of the input is lowered to. A solution of the input then gives one of
the query (`firstOrder_model`), whatever graph `Gs` the constraints of the input are read with,
whatever representatives `C.rep` the values of its variables are lowered with, and whatever graph `G`
answers the functions of the query, as long as the reading of the input is right (`InputOn`), `G`
answers the dispatchers as the input applies its function values (`AppsOk`), and it answers with
values of their types the functions that no body defines. The inputs with quotients are such ones
(`QuotModel`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Extend
open Inox.Simplified (OfTy OfTys substParams)
open Inox.Encoded (FunIn)

/-- The link lowers no function values but the variables of the input, no uninterpreted functions, no merges of maps, no operations
on floating-point numbers, no typing symbols and no refinements of results. -/
def Link.firstOrder (L : Link) : Bool :=
  L.ψr.isEmpty && L.gt.isEmpty && L.wa.isEmpty && L.υ.isEmpty && L.gf.isEmpty &&
  L.lm.isEmpty && L.lc.isEmpty && L.lf.isEmpty && L.tys.isEmpty && L.ur.isEmpty && L.mg.isEmpty &&
  L.cs.isEmpty && L.fps.isEmpty && L.nf.isEmpty && L.typFns.isEmpty && L.qf.isEmpty && L.td.isEmpty &&
  L.fnT.isEmpty

theorem Link.sig_firstOrder {L : Link} (h : L.firstOrder = true) (R : InputRead) :
    ApplyOnly (L.sig R) := by
  simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hυ⟩, hgf⟩, hlm⟩, hlc⟩, hlf⟩, htys⟩, hur⟩, hmg⟩, hcs⟩,
    hfps⟩, hnf⟩, htf⟩, hqf⟩, -⟩, -⟩ := h
  exact {
    tenv := rfl
    unints := fun f => by simp [Link.sig, hυ]
    unintsT := fun f θ => by
      simp only [Link.sig, hυ, List.lookup_nil]
      split <;> rfl
    gfuns := fun f => by simp [Link.sig, hgf]
    lams := fun c => by simp [Link.sig, hlm, hlc, hlf]
    valKinds := fun t => by
      simp [Link.sig, Link.valKindsOf, htys]
    urefs := hur
    merges := fun g kk => by simp [Link.sig, hmg]
    consts := fun g => by simp [Link.sig, hcs]
    fps := fun g => by simp [Link.sig, hfps]
    nf := fun f => by simp [Link.sig, hnf]
    tysI := fun t => by simp [Link.sig, htys, tysKept]
    typFns := htf
    qfn := fun T => by simp [Link.sig, Link.qfn, Link.qfTy, hqf] }

/-- The dispatchers of such a link are those of the variables of the input. -/
theorem Link.apps_firstOrder {L : Link} (h : L.firstOrder = true) {R : InputRead} {g : Id}
    {p : List LK × LK} (hg : (L.sig R).apps g = some p) : ∃ x, (x, g) ∈ L.ψ := by
  simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hψr, hgt⟩, hwa⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨-, hg⟩ := sig_apps_inv hg
  obtain ⟨T, hT, -⟩ := Option.bind_eq_some_iff.mp hg
  unfold Link.appTy at hT
  split at hT
  · next x g' hf =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : g' = g := by simpa using List.find?_some hf
    exact ⟨x, h2 ▸ h1⟩
  · simp [hψr, hgt, hwa] at hT

/-- The constraint `q` of the query without the assumptions that a variable equals itself, which is what
the solver's typing of a variable of a quotient, that it is the class of its representation, is read
as. -/
def dropRefl (D : List Data) (Γ : List (Id × Ty)) : Expr → Expr
  | .Assume (.Equals (.Variable x) (.Variable y)) b =>
    if x == y && ((Γ.lookup x).bind (kind D)).any (·.isFoD (foNames D)) then dropRefl D Γ b
    else .Assume (.Equals (.Variable x) (.Variable y)) b
  | q => q

/-- A constraint holds where it does without these assumptions. -/
theorem dropRefl_sound [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} (hO : O.Sound)
    (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P) {Γ : List (Id × Ty)} {vs : List Value}
    {bs : List Binding} (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd))
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) {f : Int} : ∀ {q : Expr},
    feval G O P f (.Env [] bs) (dropRefl D Γ q) = .Ok (.BoolV true) →
      feval G O P f (.Env [] bs) q = .Ok (.BoolV true) := by
  intro q
  fun_induction dropRefl D Γ q with
  | case1 x y b h ih =>
    intro hb
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, Option.bind_eq_some_iff] at h
    obtain ⟨rfl, k, ⟨T, hT, hk⟩, hfo⟩ := h
    obtain ⟨v, hx, hv⟩ := bind_lookup_typed Γ vs bs hbs hvs x T hT
    have hxv : feval G O P f (.Env [] bs) (.Variable x) = .Ok v := by
      simp [fevalA, env_vars, hx]
    have he := feval_equals_ok hxv hxv
    rw [value_eq_hasV hD hO P hPD (eqTy_of_kind hF hk hfo) hv hv] at he
    rw [fevalA, feval_boolA, he]
    simpa using ih hb
  | case2 => exact id
  | case3 => exact id

/-- Whether the constraint `q'` of the query is one that a constraint of the input is lowered to, but
for the assumptions that variables equal themselves. -/
def firstOrderArm (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  R.final.any fun q => holdsCheck (L.sig R) R.sorted (fun _ => false) (fun _ _ _ _ => false) []
    (L.ctx R) [] [] [] [] 1000 q
    (dropRefl (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q')

/-- The constructors have no fields of function types. -/
def noFnFields (cs : List Constructor) : Bool :=
  cs.all fun | .Constructor _ _ fs => fs.all fun | .Param _ T => !isArrow T

/-- No value of a parameter of a quantifier that fails is one of a variable of the query. -/
def noAdtWits (R : InputRead) (L : Link) : Bool :=
  R.final.all fun q => (conjNegs 1000 q).all fun
    | .Forall ps _ => (keysOf (L.wg R) L.ω ps).isEmpty
    | _ => true

/-- The type is one of sets or maps. -/
def isCollTy : Ty → Bool
  | .SetType _ | .MapType _ _ => true
  | _ => false

/-- The values of the type `T`, where it is an instance of a sort, are lowered as ones without function
values. -/
def dataNoFn (R : InputRead) (L : Link) : Ty → Bool
  | .ADTType s Us => L.dataKind R (L.nm s (erase_all Us)) || !L.fnSort R (L.nm s (erase_all Us))
  | _ => true

/-- The type `T` of a variable of the input is one of scalars, a datatype, or one of sets or maps whose
elements have kinds, without function values. -/
def foVarTy (R : InputRead) (L : Link) (T : Ty) : Bool :=
  (isPrimTy T || isDataTy T || isCollTy T) && dataNoFn R L T && (L.fk R T).isNone &&
    if isCollTy T then (smKind L.τ (L.ds R) T).isSome && richFree (L.ds R) T
    else (smKind L.τ (L.ds R) T).isNone

theorem foVarTy_spec {R : InputRead} {L : Link} {T : Ty} (h : foVarTy R L T = true) :
    (isPrimTy T || isDataTy T || isCollTy T) = true ∧ L.fk R T = none ∧ dataNoFn R L T = true ∧
      (((isPrimTy T || isDataTy T) = true ∧ smKind L.τ (L.ds R) T = none) ∨
        (isCollTy T = true ∧ (smKind L.τ (L.ds R) T).isSome = true ∧ richFree (L.ds R) T = true)) := by
  simp only [foVarTy, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := h
  refine ⟨h1, h2, h0, ?_⟩
  split at h3
  · next hc => exact .inr ⟨hc, Bool.and_eq_true_iff.mp h3⟩
  · next hc =>
    refine .inl ⟨?_, Option.isNone_iff_eq_none.mp h3⟩
    simpa [hc] using h1

/-- The variable `p` of the input is of a type of functions, and the query applies its values by a
dispatcher, or doesn't mention it. -/
def fnVarQ (R : InputRead) (L : Link) (p : Id × Ty) : Bool :=
  isFunArrow p.2 && (L.fk R p.2).isNone &&
    ((L.ψ.lookup p.1).isSome || (fnTyGraph (L.cg R) p.2).isNone)

/-- `linkCheckWith` for a link that lowers no function value but variables, of an input whose variables
are scalars, datatypes, sets, maps and functions, and which the query reads by no witness. -/
def firstOrderCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckWith (firstOrderArm R r L) R r L && L.firstOrder && (L.wkeys R).isEmpty &&
  R.vars.all (fun p => foVarTy R L p.2 || fnVarQ R L p) &&
  noFnFields R.ctors &&
  R.sorts.all (fun | .Sort s _ _ _ => (invLowFn R r L s).isNone && (invLowFnA R r L s).isNone) &&
  noAdtWits R L &&
  (freeSigs r).all (fun s => !s.app && !s.fail && !s.ord)

/-- An environment that is lowered as the one with the representatives of its values. -/
theorem envOk_reps {G : Graph} {O : Oracle} {P P0 : Program} {K : CMap} {C : Codes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd Cd0 : Vals} {B : Int}
    {Γ : Id → Option (Expr × LK)} {bs bsR : List Binding} {env0 env' : Env} {CT : DCodes} {G0 : Graph}
    (hRs : RepsSmaller C.rep) (hE0 : EnvOk G0 O P0 K C.flat T Cd0 B Γ (.Env [] bs) env0 CT)
    (hER : EnvOk G O P K C.flat T Cd0 B Γ (.Env [] bsR) env' CT)
    (hbs : ∀ x v, lookup_var bs x = .Ok v → lookup_var bsR x = .Ok (repOf C.rep v))
    (hH : ∀ x y k v, Γ x = some (y, k) → lookup_var bs x = .Ok v → Has T Cd0 k v → Has T Cd k v) :
    EnvOk G O P K C T Cd B Γ (.Env [] bs) env' CT := by
  intro x y k hx
  obtain ⟨v, hv, hh, -⟩ := hE0 x y k hx
  obtain ⟨w, hw, -, v', hvk, he⟩ := hER x y k hx
  have := (hbs x v hv).symm.trans hw
  cases this
  exact ⟨v, hv, hH x y k v hx hv hh, v', vk_flat.mpr ⟨_, repOf_spec hRs v, hvk⟩, he⟩

/-- The types of scalars, datatypes, sets and maps aren't types of functions. -/
theorem not_funArrow_of_data {T : Ty} (h : (isPrimTy T || isDataTy T || isCollTy T) = true) :
    isFunArrow T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isCollTy, isFunArrow]

theorem bind_repOf {rep : Id → List Ty → List Value → List Value} : ∀ {xs : List Id} {vs : List Value}
    {bs : List Binding}, bind_all xs vs = .Ok bs → ∃ bsR, bind_all xs (vs.map (repOf rep)) = .Ok bsR ∧
      ∀ x v, lookup_var bs x = .Ok v → lookup_var bsR x = .Ok (repOf rep v)
  | [], [], _, h => by
    simp only [bind_all, Result.Ok.injEq] at h
    subst h
    exact ⟨[], by simp [bind_all], fun x v h => by simp [lookup_var] at h⟩
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | y :: xs, a :: vs, bs, h => by
    rw [bind_all] at h
    split at h
    · next bs0 h0 =>
      simp only [Result.Ok.injEq] at h
      subst h
      obtain ⟨bsR, h1, h2⟩ := bind_repOf (rep := rep) h0
      refine ⟨.Binding y (repOf rep a) :: bsR, by simp [bind_all, h1], fun x v hx => ?_⟩
      simp only [lookup_var] at hx ⊢
      split at hx
      · next he => cases hx; simp [he]
      · next he => simp only [he, dite_false]; exact h2 x v hx
    all_goals cases h

theorem noFn_fields {O : Oracle} {R : InputRead} {cs : List Constructor} {ss : List ADTSort}
    {σ σ' : List (Id × Ty)} {tps Us : List Ty} : ∀ {fs : List Param} {vs : List Value},
    (fs.all fun | .Param _ T => !isArrow T) = true → OfTys cs ss (substParams σ fs) vs →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true → fnFieldOk R σ' T0 = true →
          (R.total = true → tps = Us) →
          FunPlain O R (fnFieldTy (arrowAt σ' T0)) w ∧
            ∀ E, O.has_type R.program (.Env [] E) w (erase (fnFieldTy (arrowAt σ' T0))) = true) fs vs
  | [], _, _, h => by cases h; exact .nil
  | .Param _ T :: fs, _, hf, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hf
    cases h with
    | cons _ hr =>
      exact .cons (fun ha => by rw [hf.1] at ha; cases ha) (noFn_fields hf.2 hr)

/-- Values of datatypes without fields of function types have none (`FieldFns`). -/
theorem fieldFns_none {O : Oracle} {R : InputRead} (h : noFnFields R.ctors = true) {T : Ty}
    (hT : (isPrimTy T || isDataTy T || isCollTy T) = true) {v : Value} (hv : OfTy R.ctors R.sorts T v) :
    FieldFns O R T v := by
  cases hv with
  | adt hc hs hl hvs he =>
    intro fs tparams inv eq hc' hs'
    cases hc.symm.trans hc'
    cases hs.symm.trans hs'
    exact noFn_fields (List.all_eq_true.mp h _ (Inox.Simplified.lookup_ctor_mem hc).1) hvs
  | _ => first | (simp [isPrimTy, isDataTy, isCollTy] at hT; done) | simp only [FieldFns]

section
variable [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] in
/-- A value without function values is of its kind whatever function values the kinds of function values
have. -/
theorem has_noClo_code {T : Id → List Ty → Option (Id × List LK)} {Cd0 Cd : Vals}
    (hc : ∀ g v, Cd0.code g v → contains_function v = true) (hd : ∀ v, Cd0.data v → Cd.data v)
    {k : LK} {v : Value} (h : Has T Cd0 k v) : contains_function v = false → Has T Cd k v := by
  have mem : ∀ {xs : List Value}, any_contains_function xs = false → ∀ x ∈ xs,
      contains_function x = false := fun {xs} h x hx => by
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      simp only [any_contains_function, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact ih h.2 hx
  have memE : ∀ {xs : List MapEntry}, any_contains_function_map xs = false →
      ∀ a b, MapEntry.MapEntry a b ∈ xs → contains_function a = false ∧ contains_function b = false :=
    fun {xs} h a b hx => by
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      cases y
      simp only [any_contains_function_map, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp hx with hx | hx
      · cases hx
        simpa [and_assoc] using h.1
      · exact ih h.2 hx
  induction h with
  | int n => exact fun _ => .int n
  | prim h => exact fun _ => .prim h
  | any v => exact fun _ => .any v
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro h
    simp only [contains_function, any_contains_function, Bool.or_eq_false_iff] at h ihr
    exact .tupleCons (ih h.1) (ihr h.2)
  | data hk _ hv ih =>
    intro h
    simp only [contains_function] at h ih
    exact .data hk (ih h) (hd _ hv)
  | code h => exact fun h' => by rw [hc _ _ h] at h'; cases h'
  | wrap i => exact fun _ => .wrap i
  | bool b => exact fun _ => .bool b
  | mset _ hA hn ih =>
    intro h
    simp only [contains_function] at h
    exact .mset (fun x hx => ih x hx (mem h x hx)) hA hn
  | mmap _ _ _ hA hB hn ih1 ih2 ih3 =>
    intro h
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact .mmap (fun a b hm => ih1 a b hm (memE h.1 a b hm).1)
      (fun a b hm => ih2 a b hm (memE h.1 a b hm).2) (ih3 h.2) hA hB hn
  | bv h => exact fun _ => .bv h
  | char h => exact fun _ => .char h
  | unit => exact fun _ => .unit
  | real h => exact fun _ => .real h
  | sbv h => exact fun _ => .sbv h
  | fn h => exact fun h' => by rw [hc _ _ h] at h'; cases h'
  | fp h hc => exact fun _ => .fp h hc
  | rm m => exact fun _ => .rm m
  | str h => exact fun _ => .str h
  | tupd _ ih =>
    intro h
    exact .tupd (ih h)

/-- The values of the variables of a solution, where the types of these are scalars, datatypes, sets
and maps, of `Q`, or functions. -/
theorem values_of_firstOrder (hO : O.Sound) (hTW : O.TypingWF R.program) (hft : R.funTysOk = true)
    {Q : Ty → Prop} (hvT : ∀ p ∈ R.vars, ((isPrimTy p.2 || isDataTy p.2 || isCollTy p.2) = true ∧ Q p.2) ∨
      isFunArrow p.2 = true) {vs : List Value}
    (hvsT : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
        O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2)) :
    List.Forall₂ (fun v T => ((isPrimTy T || isDataTy T || isCollTy T) = true ∧ Q T ∧
      OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false) ∨
      (isFunArrow T = true ∧ FunPlain O R T v ∧
        ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) vs
      (R.vars.map Prod.snd) := by
  have hvsE := erased_vars (E0 := fun _ => R.bindsOf vs) hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI := typed_vars_erased (typed_vars hO hTW hft (fun T hc => by simp [tyEnv, hc]) R.vars vs
    (fun _ h => h) (funTyped_vars hO hTW hft R.vars vs (fun _ h => h) (closed_vars hO hTW _ vs hvsT)))
    hvsE
  have key : ∀ {ps : List (Id × Ty)} {us : List Value}, (∀ p ∈ ps, p ∈ R.vars) →
      List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧
        isFnTy T = false) ∨ (FunPlain O R T v ∧
          ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) us (ps.map Prod.snd) →
      List.Forall₂ (fun v T => ((isPrimTy T || isDataTy T || isCollTy T) = true ∧ Q T ∧
        OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false) ∨
        (isFunArrow T = true ∧ FunPlain O R T v ∧
          ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) us
        (ps.map Prod.snd) := by
    intro ps
    induction ps with
    | nil => intro us _ h; cases h; exact .nil
    | cons p ps ih =>
      intro us hm h
      cases h with
      | cons h hs =>
        refine .cons ?_ (ih (fun q hq => hm q (.tail _ hq)) hs)
        rcases hvT p (hm p (.head _)) with ⟨hT, hQ⟩ | hT
        · refine .inl ⟨hT, hQ, h.resolve_right fun h => ?_⟩
          have := h.1.1
          revert hT this
          cases p.2 <;> simp [isPrimTy, isDataTy, isCollTy, isArrow]
        · refine .inr ⟨hT, h.resolve_left fun h => ?_⟩
          have := h.2.2
          revert hT this
          cases p.2 <;> simp [isFunArrow, isFnTy]
  exact key (fun _ h => h) hvsI

/-- What the lowering of a link of an input without lambdas says of the functions and the constructors of the
input and the query, on the graphs `Gs` and `G`, with the codes `C` of the values. -/
structure LinkLowers (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop where
  first : ApplyOnly S
  funs : Funs Gs O Ps P S
  ctors : Ctors Ps P S
  none : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k
  inl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
    ∀ ts, S.inlT f = some ts → ts = tparams
  part : partialFns Ps = true → S.isPartial = true

/-- A solution of the input gives one of the query of a link that `firstOrderCheck` accepts, where
the constraints of the input are read with the graph `Gs`, the values of its variables are lowered
with the representatives `C.rep`, and `G` answers the functions of the query that no body defines,
the dispatchers as the input applies its function values. The function values of the variables are of
the kinds of their dispatchers (`hHasF`). -/
theorem firstOrder_model (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) (hsrc : sourceCheck r = true)
    (hchk : firstOrderCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L)) {Gs G : Graph} [(L.sig R).Applies Gs] [G.Unfolds] {C : Codes} {Cd : Vals}
    {GT : Ty → Prop} (hflat : C.flat = codesT O R.program (linkCd O R.program))
    (hRs : RepsSmaller C.rep) (hRT : RepsTyped O R.program L.μ C.rep)
    (hGT : ClosedTys R.ctors R.sorts GT) (hRO : RepsOfTy R.ctors R.sorts GT C.rep)
    (hvG : ∀ p ∈ R.vars, isFunArrow p.2 = false → GT (erase p.2))
    (hquotF : ∀ c fs, CtorIn c fs R.program → (L.sig R).quots c = true →
      ∀ f ∈ fieldNames fs, (L.sig R).quotf f = true)
    (hIn : InputOn Gs G O R.program (linkProgram R r L) (L.sig R) C Cd
      (linkCT O (linkCd O R.program) R L) (linkCd O R.program) (L.sig R).held)
    (hGs : (L.sig R).hasQuots = false → Gs = noGraph)
    (hGf : ∀ s ∈ freeSigs r, G s.name = none ∨ GraphTy G (dataOf r) s)
    (hGn : ∀ f o g ks k, (L.sig R).funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O R.program (L.sig R).kinds Cd (L.sig R).cmap C
        (linkCT O (linkCd O R.program) R L) f o g ks k)
    {vs : List Value} {bs : List Binding}
    (hvsT : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
        O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2))
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hHas : ∀ k v T E, O.has_type R.program E v T = true → contains_function v = false →
      Has (L.sig R).kinds (CodeTy O R L) k v → Has (L.sig R).kinds Cd k v)
    (hHasF : ∀ x T g v, R.vars.lookup x = some T → isFunArrow T = true → L.ψ.lookup x = some g →
      lookup_var bs x = .Ok v → (∀ E, O.has_type R.program (.Env [] E) v (erase (L.dTy R g)) = true) →
        CodeTy O R L g v → Cd g v)
    (hAp : AppsOk Gs G O R.program (L.sig R) C Cd (linkCT O (linkCd O R.program) R L))
    (hGa : ∀ g p, (L.sig R).apps g = some p → G g ≠ none)
    (hsol : ∀ q ∈ R.final, ∃ n, ftruth Gs O R.program n (.Env [] bs) q = .Ok true) :
    ∃ vs', FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r) ∧
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' ∧
      LinkLowers Gs G O R.program (linkProgram R r L) (L.sig R) C Cd (linkCT O (linkCd O R.program) R L) ∧
      ∃ bs', bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' =
          .Ok bs' ∧ EnvOk G O (linkProgram R r L) (L.sig R).cmap C (L.sig R).kinds Cd 0 (L.ctx R)
            (.Env [] bs) (.Env [] bs') (linkCT O (linkCd O R.program) R L) := by
  let cd : Ty → Value → Int := linkCd O R.program
  simp only [firstOrderCheck, noAdtWits, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff,
    Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hlinkL, hFO⟩, hwk⟩, hvT⟩, hnf⟩, hinv⟩, hnaw⟩, hfs⟩ := hchk
  have hS := L.sig_firstOrder hFO R
  have hFO' := hFO
  simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at hFO'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hψre, hgte⟩, hwae⟩, hυe⟩, hgfe⟩, hlme⟩, hlce⟩, hlfe⟩, htyse⟩, hure⟩, hmge⟩,
    hcse⟩, hfpse⟩, hnfe⟩, htfe⟩, hqfe⟩, htde⟩, hfnTe⟩ := hFO'
  have hlink := hlinkL
  unfold linkCheckWith at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, hrm⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk'⟩, hwl⟩, hrfuns⟩, hmgc⟩, ⟨hcsc, hfpc⟩⟩, hinvb⟩,
    hlmc⟩, hgtc⟩, hwac⟩, ⟨hheld, htyp⟩⟩, ⟨hgnd, hgk⟩, htdc⟩ := hlink
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hFd := foData_of_check hsrc'.1.1.1.1
  have hDo := dataOk_of_check hsrc'.1.1.1.1
  have hBI : InvsBool O R.program := invsBool_sound hO hinvb
  have hF : Funs Gs O R.program (linkProgram R r L) (L.sig R) := by
    intro f o g ks k hf
    obtain ⟨h, hn, hm⟩ := funs_name hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hfuns (h, g) hm
    simp only [hfn, hθ, hf] at hc
    exact fun _ => funCheck_sound hO hc hGs
  have hC : Ctors R.program (linkProgram R r L) (L.sig R) :=
    ctors_link hquotF rfl hctors (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq)) hσ hfk
      fun t ht => (htdc t ht).1
  -- the values of the variables of the input, and those with their representatives
  have hvC : ∀ x T, R.vars.lookup x = some T → foVarTy R L T = true ∨ fnVarQ R L (x, T) = true :=
    fun x T hx => Bool.or_eq_true_iff.mp (hvT _ (Inox.Lowered.mem_of_lookup hx))
  have hvs := values_of_firstOrder (Q := fun T => GT (erase T)) hO hTW hft (fun p hp =>
    (Bool.or_eq_true_iff.mp (hvT p hp)).imp (fun h =>
      ⟨(foVarTy_spec h).1, hvG p hp (not_funArrow_of_data (foVarTy_spec h).1)⟩)
      fun h => by simp only [fnVarQ, Bool.and_eq_true] at h; exact h.1.1) hvsT
  obtain ⟨bsR, hbsR, hlR⟩ := bind_repOf (rep := C.rep) hbs
  have hclo : ∀ {T v}, FunPlain O R T v → repOf C.rep v = v := fun h => by
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure h
    have h := repOf_spec hRs (.ClosureV ps b e)
    generalize repOf C.rep (.ClosureV ps b e) = w at h ⊢
    cases h with
    | leaf => rfl
  have hof : ∀ {T v}, GT (erase T) → OfTy R.ctors R.sorts T v →
      OfTy R.ctors R.sorts T (repOf C.rep v) := fun hG hv =>
    ofTy_repV hGT hRO (repOf_spec hRs _) hG hv
  let g0 : Id → Value := queryVal O cd R r L bs [] [] fun _ => 0
  let g : Id → Value := queryVal O cd R r L bsR [] [] fun _ => 0
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  obtain ⟨bs0, -, hl0⟩ := bind_map g0 (Γt.map Prod.fst)
  obtain ⟨bs', hbs', hl'⟩ := bind_map g (Γt.map Prod.fst)
  have hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R) := dataHas_link hC.ctorInj hdm
  have hvD : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false → foVarTy R L T = true :=
    fun x T hx hf => (hvC x T hx).resolve_right fun h => by simp [fnVarQ, hf] at h
  have hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none →
      L.fk R T = none → (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := fun x T hx hf hk _ => by
    rcases (foVarTy_spec (hvD x T hx hf)).2.2.2 with h | h
    · simp [h.1]
    · rw [show smKind L.τ (L.ds R) T = none from hk] at h; cases h.2.1
  have hfkN : ∀ x T, R.vars.lookup x = some T → L.fk R T = none := fun x T hx =>
    (hvC x T hx).elim (fun h => (foVarTy_spec h).2.1) fun h => by
      simp only [fnVarQ, Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.2
  have hff : ∀ {T v}, isFunArrow T = true → FunPlain O R T v → FieldFns O R T v := fun {T _} h h' => by
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure h'
    cases T <;> simp [isFunArrow] at h
    simp only [FieldFns]
  have hE0 := noInput_env (G := G) (P0 := linkProgram R r L) (L0 := L) (g := g0) hC hlinkL rfl rfl hbs
    (hvs.imp fun _ _ h => h.elim (fun h => fieldFns_none hnf h.1 h.2.2.1) fun h => hff h.1 h.2.1)
    (fun x T y hx hy => by
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
      exact ⟨v, hv1, hv2.imp (fun h => ⟨h.2.2.1, h.2.2.2.2⟩) And.right,
        by simp only [g0, queryVal, hy, hx, hv1]⟩)
    hl0 hDH hpd hO hTW (fun x T k v hx hk => by rw [hfkN x T hx] at hk; cases hk)
  have hgR : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧ lookup_var bsR x = .Ok (repOf C.rep v) ∧
        ((isFunArrow T = false ∧ OfTy R.ctors R.sorts T v ∧ OfTy R.ctors R.sorts T (repOf C.rep v) ∧
          HasNA O R.program T v ∧ isFnTy T = false) ∨
        (isFunArrow T = true ∧ repOf C.rep v = v ∧ FunPlain O R T v ∧
          ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) (repOf C.rep v))
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ
            (L.ds R) (L.fk R) T (repOf C.rep v)) := by
    intro x T y hx hy
    obtain ⟨v, hv1, h⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
    exact ⟨v, hv1, hlR x v hv1, h.imp (fun ⟨hT, hG, ho, hn, hf⟩ => ⟨not_funArrow_of_data hT, ho, hof hG ho, hn, hf⟩)
      fun ⟨hT, hp, ht⟩ => ⟨hT, hclo hp, hp, ht⟩, by simp only [g, queryVal, hy, hx, hlR x v hv1]⟩
  have hgN : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bsR x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ
            (L.ds R) (L.fk R) T v) := fun x T y hx hy =>
    let ⟨_, _, h1, h, he⟩ := hgR x T y hx hy
    ⟨_, h1, h.imp (fun h => ⟨h.2.2.1, h.2.2.2.2⟩) fun h => by rw [h.2.1]; exact h.2.2, he⟩
  have hER := noInput_env (G := G) (P0 := linkProgram R r L) (L0 := L) (g := g) hC hlinkL rfl rfl
    hbsR (List.forall₂_map_left_iff.mpr
      (hvs.imp fun _ _ h => h.elim (fun h => fieldFns_none hnf h.1 (hof h.2.1 h.2.2.1))
        fun h => by rw [hclo h.2.1]; exact hff h.1 h.2.1)) hgN hl' hDH hpd hO hTW
    (fun x T k v hx hk => by rw [hfkN x T hx] at hk; cases hk)
  have hdE : ∀ s Us e, ekOf L.τ (L.ds R) (.ADTType s Us) = some e → elK (L.sig R).eqSorts e = true := by
    intro s Us e he
    simp only [ekOf] at he
    split at he
    · next hr => cases he; exact (richAt_spec hr).2.2.2
    · split at he
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        cases he; exact (elemData_spec hc.2).2.1
      · cases he
  have hEnv : EnvOk G O (linkProgram R r L) (L.sig R).cmap C (L.sig R).kinds Cd 0 (L.ctx R)
      (.Env [] bs) (.Env [] bs') (linkCT O cd R L) := by
    rw [← hflat] at hE0 hER
    refine envOk_reps hRs hE0 hER hlR fun x y k v hx hv hh => ?_
    have hxT : ∃ T, R.vars.lookup x = some T := by
      cases hT : R.vars.lookup x with
      | none => simp [Link.ctx, hT] at hx
      | some T => exact ⟨T, rfl⟩
    obtain ⟨T, hxT⟩ := hxT
    obtain ⟨v', hv', hvT'⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsT x T hxT
    cases hv'.symm.trans hv
    have hN : contains_function v = false → Has (L.sig R).kinds Cd k v := fun hN => by
      rcases hvT' with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact hHas k v _ _ h hN hh
    obtain ⟨v', hv', hvO⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hxT
    cases hv'.symm.trans hv
    have hx' := hx
    unfold Link.ctx at hx'
    split at hx'
    swap
    · cases hx'
    next y0 T' h1 h2 =>
    cases h2.symm.trans hxT
    rcases hvC x T hxT with hc | hc
    swap
    · -- a function value
      simp only [fnVarQ, Bool.and_eq_true] at hc
      obtain ⟨⟨hf, -⟩, hc⟩ := hc
      simp only [hf, ite_true] at hx'
      split at hx'
      · next gn hgn =>
        simp only [hfnTe, List.lookup_nil, Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨-, rfl⟩ := hx'
        cases hh with
        | code h =>
          have hO' := hvO.resolve_left fun h => by have := not_funArrow_of_data h.1; rw [hf] at this; cases this
          obtain ⟨Ts, U, hxT', hgT, -⟩ := appCheckL_spec (hψ (x, gn) (Inox.Lowered.mem_of_lookup hgn))
          rw [xTy_fv (fvTy_var h2)] at hxT'
          cases hxT'
          exact .code (hHasF x _ gn v hxT hf hgn hv
            (by simpa only [Link.dTy, hgT, Option.getD_some] using hO'.2.2) h)
      · next hgn =>
        simp only [hgn, Option.isSome_none, Bool.false_or, Option.isNone_iff_eq_none] at hc
        simp [hc] at hx'
    obtain ⟨hp, hfk, hdn, hs⟩ := foVarTy_spec hc
    have hfa := not_funArrow_of_data hp
    have hO' := hvO.resolve_right fun h => by rw [h.1] at hfa; cases hfa
    simp only [hfa, Bool.false_eq_true, ite_false] at hx'
    split at hx'
    · next k0 hk0 =>
      cases hx'
      refine hN (foV_noClo (has_foV hC.eqKinds.fo hh (elK_foK (ekOf_elK hdE (A := T) ?_))))
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      · rw [hk0] at h; cases h
      · revert h hk0; cases T <;> simp [isCollTy, smKind]
    · next hk0 =>
      have hpT := (hs.resolve_right fun h => by rw [hk0] at h; cases h.2.1).1
      simp only [hfk] at hx'
      split at hx'
      · cases hx'
        cases hh with
        | wrap i => exact .wrap i
      · rcases ctxD_cases L R y0 T with he | ⟨i, s, Us, rfl, hdk, hi, he⟩ | ⟨Ts, _, rfl, -⟩ |
          ⟨_, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩
        · rw [he] at hx'
          have hk : k = varKindOfTy T := by
            unfold ctxOf at hx'
            split at hx' <;> cases hx' <;> rfl
          rw [hk]
          exact has_var_of_typed hO'.2.2.1 hO'.2.2.2.2
            (by revert hpT; cases T <;> simp [isPrimTy, isDataTy, bagPropFree])
        · rw [he] at hx'
          cases hx'
          have hi' : i = L.nm s (erase_all Us) := (instIs_spec hi).1.symm
          simp only [dataNoFn, ← hi', Bool.or_eq_true, Bool.not_eq_true'] at hdn
          rcases hdn with hdn | hdn
          · exact hN (dataKind_noClo hdn hh)
          · rcases Bool.or_eq_true_iff.mp hdk with h | h
            · exact hN (dataKind_noClo h hh)
            · simp [hdn] at h
        all_goals simp [isPrimTy, isDataTy] at hpT
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b R.program ∧
      ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
    intro f ps b h
    simp only [Link.sig] at h
    split at h
    · cases h
    split at h
    · next f0 tps ps0 _ _ b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, ⟨_, _, hl⟩, fun ts ht => by simpa [Link.sig, hl] using ht.symm⟩
      · cases h
    · cases h
  -- the query
  have ht := htyped
  simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  have hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L) L.μ := refCtors_of (K := (L.sig R).cmap) ht.1.1
  have hInone : ∀ {kd ok s g}, (∀ s tps i eq, ADTSort.Sort s tps i eq ∈ R.sorts →
      invLowFnW kd ok R r L s = none) → invLowFnW kd ok R r L s ≠ some g := by
    intro kd ok s g hn h
    have h0 := h
    unfold invLowFnW at h0
    split at h0
    · next s0 _ _ hl =>
      cases lookup_sort_name hl
      rw [hn _ _ _ _ (Inox.Simplified.lookup_sort_mem hl)] at h
      cases h
    · cases h0
  have hI1 : ∀ s g, invLowFn R r L s ≠ some g := fun s g => hInone fun s tps i eq hm =>
    Option.isNone_iff_eq_none.mp (hinv _ hm).1
  have hI2 : ∀ s g, invLowFnA R r L s ≠ some g := fun s g => hInone fun s tps i eq hm =>
    Option.isNone_iff_eq_none.mp (hinv _ hm).2
  have hnd' : ((L.wkeys R).map Prod.fst).Nodup := by rw [hwk]; exact .nil
  have hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ ([] : List (Id × Value)) := by
    intro y hy
    exfalso
    simp only [adtWitOk, List.any_eq_true] at hy
    obtain ⟨q, hq, e, he, hy⟩ := hy
    have := hnaw q hq e he
    split at hy
    · simp only [List.isEmpty_iff] at this
      rw [this] at hy
      simp at hy
    · cases hy
  have hHV := noInput_hasV (L0 := L) (AW := []) (AWg := []) (sk := fun _ => 0) (bs := bsR) hO hTW hsrc
    hlinkL hinst rfl rfl rfl rfl rfl rfl rfl
    (fun y ps b h hl => by rw [hlme] at hl; cases hl) hgN hpd hRCw hnd'
    (fun _ h => by cases h) hAWadt
  -- the values of the variables of sets and maps, with the representatives of their elements
  have hSm : ∀ {T T0 : Ty} {u v : Value}, isCollTy T = true → richFree (L.ds R) T = true →
      RepV C.rep u v → OfTy R.ctors R.sorts T u → OfTy R.ctors R.sorts T v → HasNA O R.program T u →
      smTyOk (dataOf r) L.τ L.τs (L.ds R) L.μ T T0 = true →
        O.has_type (linkProgram R r L) (.Env [] []) (lowerQ R.ctors R.sorts cd (L.sig R).ctors
          L.τ L.τs L.μ (L.ds R) (L.fk R) T v) T0 = true := by
    intro T T0 u v hc hrf hr hu hv hna hT
    refine sm_has_typeR (K := (L.sig R).cmap) (Cd0 := CodeTy O R L) (Cd := Cd) (C := C) hO hTW hTQ hdm hRCw
      (fun a c hm => List.all_eq_true.mpr (ht.2 (a, c) hm)) (hflat ▸ hDH)
      (E := (L.sig R).eqSorts) (dataFo_link L R) hC.ctorInj ?_ (fun k v T h1 h2 h3 =>
        hHas k v T _ h1 (foV_noClo (has_foV hC.eqKinds.fo h3 (elK_foK h2))) h3)
      (fun h => hIn.src.keeps.el (elK_clK hC.eqCl h))
      (fun h _ _ h1 => ⟨foV_noClo (has_foV hC.eqKinds.fo h1.1 (elK_foK h)),
        (hIn.src.keeps.el (elK_clK hC.eqCl h)).clo h1⟩)
      hdE hT hrf hr hu hv
      (hasNA_has (fun Ts hTs => by subst hTs; cases hc)
        (by revert hc; cases T <;> simp [isCollTy, isArrow]) hna)
    · intro s Us e hn he hok u v hr hv htu
      simp only [ekOf, hn, Bool.false_eq_true, ite_false] at he
      split at he
      · next hc =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨rfl, hs⟩ := hc
        have hs : L.elemData R s = true := hs
        have hft := (elemData_spec hs).2.2
        have hlow : lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s []) v =
            lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s []) v := by
          simp only [lowC, richIn_field hdm hft, Bool.false_eq_true, ite_false]
          rw [unCanon_self (valTy_fieldTy hdm hv hft), lowerIn_none rfl]
        rw [hlow]
        exact lower_typedR (fns := R.funs) (is := R.interps) (eqm := _) (cd := cd) (K := (L.sig R).cmap) hO hTW hTQ hdm hRCw hRs hRT
          (fun s g h => absurd h (hI1 s g)) (sizeOf u + 1) u (by omega)
          (sizeOf (env_types (Env.Env [] [])) + sizeOf (Ty.ADTType s []) + 1)
          (.ADTType s []) _ (.Env [] []) (.Env [] []) (by omega) htu
          (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]
              exact hft) _ hr _ (lowerT_low _ _ _ _ _ _)
      · cases he
  have hTy := noInput_typed (L0 := L) (AW := []) (AWg := []) (sk := fun _ => 0) (bs := bsR) hO hTW hTQ
    htyped hlinkL rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hRs hRT
    (fun x T y hx hy =>
      let ⟨v, _, hvR, h, he⟩ := hgR x T y hx hy
      h.elim (fun ⟨ha, hv, ho, hn, hf⟩ =>
        let hT := foVarTy_spec (hvD x T hx ha)
        ⟨v, _, repOf_spec hRs v, .inr (hT.2.2.2.imp (fun h => ⟨h.1, h.2, hT.2.1⟩) fun h =>
          ⟨h.2.1, fun _ => hSm h.1 h.2.2 (repOf_spec hRs v) hv ho hn⟩), hvR, .inl ⟨ho, hn, hf⟩, he⟩)
      fun ⟨ha, hr, hp⟩ => ⟨v, v, by have := repOf_spec hRs v; rwa [hr] at this, .inl ⟨rfl, fun h => by
        cases T <;> simp [isFunArrow] at ha
        simp [smKind] at h⟩, by rw [hvR, hr], .inr hp, by rw [hr] at he; exact he⟩)
    hDH hC hRCw (fun s g h => absurd h (hI1 s g)) (fun s g h => absurd h (hI1 s g))
    (fun x T k v hx hk => by rw [hfkN x T hx] at hk; cases hk) hDo
    (foData_of_source hsrc) (fun _ s g h => absurd h (hI2 s g)) (fun _ s g h => absurd h (hI2 s g)) hnd' (fun _ h => by cases h) hAWadt
  have hpt : partialFns R.program = true → (L.sig R).isPartial = true := fun h => by
    simp only [partialFns, InputRead.program] at h
    cases ht : R.total <;> simp [Link.sig, ht] at h ⊢
  refine ⟨_, freeOk_of_bodiesApp _ hDo hFd hsrc'.1.1.1.2 ⟨by simp [freeBodies], fun p hp hA hFl => ?_⟩
      (fun s hs h => by have := hfs s hs; simp [h] at this)
      (fun s hs h => by have := hfs s hs; simp [h] at this) (fun s hs => (hfs s hs).2),
    hTy.imp fun _ _ h => h (.inl hfnTe), ⟨hHV, bs', hbs', fun q' hq' => ?_⟩,
    ⟨hS, hF, hC, hGn, hInl, hpt⟩, bs', hbs', hEnv⟩
  · refine (hGf _ (List.of_mem_zip hp).1).imp (fun h => ⟨h, ?_⟩) id
    have hap : (L.sig R).apps p.1.name = none := by
      cases h' : (L.sig R).apps p.1.name with
      | none => rfl
      | some q => exact absurd h (hGa _ _ h')
    have h := hfree p hp
    simp only [hA, hFl, Bool.false_eq_true, ↓reduceIte, hap, Option.isSome_none, hυe, hmge, hcse, hfpse,
      hlfe, List.any_nil, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    rw [kind_spec hk]
    exact infer_sound hDo hFd _ _ _ k (h.2.trans hk)
  · have h := hq q' hq'
    simp only [firstOrderArm, List.any_eq_true] at h
    obtain ⟨q, hqm, hc⟩ := h
    obtain ⟨n, hn⟩ := hsol q hqm
    obtain ⟨B, hB⟩ := holds_applyOnly (Pc := R.sorted) hO hTW hTQ hS hAp hF hC hGn hIn
      hInl hpt ⟨rfl, rfl⟩
      (fun s tps E v hd hcl ht => ⟨hHas _ v _ E ht (dsorts_noCloT hO hTW hd hcl ht)
        (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht), dsorts_noCloT hO hTW hd hcl ht⟩)
      (fun v' a c s' E' hw h => by
        simp only [Link.sig] at hw
        split at hw
        · next c0 s0 h1 h2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          have hc := List.all_eq_true.mp hwl _ (Inox.Lowered.mem_of_lookup h1)
          simp only [h2] at hc
          exact wrap_typed hO hTQ hc h
        · cases hw) hBI rfl hEnv hc hn
    exact ⟨B, .inl (Inox.FMono.ftruth_of_bool (dropRefl_sound hO hDo hFd
      (progData_programWithR _ _ _ _ _) hHV hbs' (hB B (le_refl _))))⟩

end

end Inox.Joined
