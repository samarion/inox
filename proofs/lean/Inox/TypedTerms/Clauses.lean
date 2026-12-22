/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.PairTypes
import Inox.TypedTerms.Steps
import Inox.TypeSubst

/-!
# The clauses that the typing of a term gives

Of the terms `rs` of a script that hold values of types of the input, and of those that hold their
parts (`Inox.TypedTerms.close`), `typingClauses` gives the clauses that the typings tell, each with
the conditions under which the term may not hold a value of its type:

- the predicate of a refinement at its term (`predLeaf`), as a translation `pr` of the predicates
  of the input gives it, of which only `PredOk` matters: what it gives of a predicate that holds is
  true;
- the invariant of the sort of a datatype at its term (`invLeaf`), which is the predicate that calls
  its function (`holds_call_of_invariant`), so `pr` translates it too;
- the call of the typing symbol of its type, up to the names of bound variables and to the type
  parameters that its environment binds (`typingLeaf`), for every type, those of functions too, and
  those that mention variables of the input, or parameters of a dependent tuple, that have the
  values of the same expressions of the input there and in the graph;
- of an element that Logos chooses of a set, that it is one of it (`chosenClauses`).

`typingClauses_sound` is the one theorem about them: they hold in each model where the clauses of
the script hold and where the terms `rs` hold values of their types, for every type.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

/-! ## The clauses -/

/-- `c`, or one of the conditions `G`. -/
def orAll (G : List SmtTerm) (c : SmtTerm) : SmtTerm :=
  G.foldr (fun g acc => .or g acc) c

/-- What a typed term gives by itself: terms that are true where it holds a value of its type. -/
abbrev Leaf := TRef → List SmtTerm

/-- The clauses that `leaf` gives of the terms `gs`. -/
def leafClauses (leaf : Leaf) (gs : List (List SmtTerm × TRef)) : List SmtTerm :=
  gs.flatMap fun (G, r) => (leaf r).filterMap fun c =>
    if __smtx_typeof (orAll G c) = .Bool then some (orAll G c) else none

/-- The elements that Logos chooses of sets are members of them: without them, they are not the
same sets. -/
def chosenClauses (sc : Scan) : List SmtTerm :=
  sc.chosen.filterMap fun (S, T) =>
    let t := SmtTerm.map_diff S (.set_empty T)
    let c := SmtTerm.or (.eq S (.set_empty T)) (.not (.eq (.set_minus S (.set_singleton t)) S))
    if decide (__smtx_typeof S = .Set T) && decide (__smtx_typeof t = T) && decide (T ≠ .None) &&
      decide (__smtx_typeof c = .Bool) then some c else none

/-- The clauses that the typings of the terms `rs`, and of their parts to the depth `n`, give. -/
def typingClauses (D : List Data) (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id)
    (leaf : Leaf) (n : Nat) (sc : Scan) (rs : List TRef) : List SmtTerm :=
  let front := rs.map fun r => ([], r)
  leafClauses leaf (close (steps D cs ss K sc) n front front) ++ chosenClauses sc

/-- A translation of the predicates of the input, in a type environment and where the variables
have the values of the terms of `ctx`, to terms that are true where the predicate holds. -/
abbrev PredTr := List TypeBinding → List CVar → Expr → List SmtTerm

/-- The predicate of a refinement at its term. -/
def predLeaf (pr : PredTr) : Leaf := fun r => match r.T with
  | .RefinementType y U p => pr r.tenv (⟨y, r.k, U, r.A, r.z, none⟩ :: r.ctx) p
  | _ => []

/-- The variable of the value in the calls of invariants. -/
def invVar : Id := "inv"

/-- The invariant of the sort of a datatype at its term: the call of its function there, at the
arguments of the type, is a predicate that `pr` translates. -/
def invLeaf (ss : List ADTSort) (pr : PredTr) : Leaf := fun r => match r.T with
  | .ADTType s args => match lookup_sort ss s with
    | .Ok (.Sort _ _ (some f) _) =>
      pr r.tenv (⟨invVar, r.k, r.T, r.A, r.z, none⟩ :: r.ctx) (.FunctionInvocation f args [.Variable invVar])
    | _ => []
  | _ => []

/-- The lowerings of a value of the kind `k` are lowerings of it of the kind `k'`. -/
def kindLe (k k' : LK) : Bool :=
  LK.eqB k k' || (k matches .any | .prim | .int | .bool | .data _ | .code _) &&
    (k' matches .any | .prim | .int | .bool | .data _ | .code _)

theorem kindLe_sound {K : Id → Option Id} {C : Codes} {k k' : LK} (h : kindLe k k' = true)
    {v w : Value} (hv : VK K C k v w) : VK K C k' v w := by
  unfold kindLe at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [← LK.eqB_eq _ _ h]; exact hv
  · simp only [Bool.and_eq_true] at h
    have hr : VK K C k v w = VR K C v w := by cases k <;> first | rfl | simp at h
    have hr' : VK K C k' v w = VR K C v w := by cases k' <;> first | rfl | simp at h
    rw [hr']; rw [hr] at hv; exact hv

/-- A typing symbol of the script: its name, the kind and the type that it is of, and, where the
type may mention variables, the expressions of the input that give their values, those that `δ`
doesn't name being variables of the input. -/
abbrev TypSym := Id × LK × Ty × Option (List (Id × Expr))

/-- The expression of the input whose value the variable `y` has. -/
def depSrc (δ : List (Id × Expr)) (y : Id) : Expr := (δ.lookup y).getD (.Variable y)

/-- The variables that the match `ps` of two types pairs have the same values: there are none
(`none`), or those of `ctx` are the values of the expressions of the input that `δ` says. -/
def pairsOk (ctx : List CVar) : Option (List (Id × Expr)) → List IdPair → Bool
  | none, ps => ps.isEmpty
  | some δ, ps => ps.all fun
    | .IdPair x y => match ctx.find? (·.x == x) with
      | some c => srcBeq c.src (some (depSrc δ y))
      | none => false

/-- The type `T` of a term, in the type environment `tenv` and the context `ctx`, is `T'` where
`δ` gives the values of the variables of `T'`, up to the names of bound variables. -/
def sameDep (tenv : List TypeBinding) (ctx : List CVar) (δ : Option (List (Id × Expr))) (T T' : Ty) :
    Bool :=
  match pairTy (Inox.tyDepth T + tenvDepth tenv + 1) tenv [] [] T T' with
  | some (some ps) => pairsOk ctx δ ps
  | _ => false

/-- The calls of the typing symbols of `tys`, functions of `S`, on the term of `r`, of those of its
type and of a kind whose lowerings those of its kind are. -/
def typingLeaf (D : List Data) (S : List Sig) (tys : List TypSym) : Leaf := fun r =>
  tys.filterMap fun (g, _) => match tys.find? (·.1 == g), S.find? (fun s => s.name == g) with
    | some (_, k, T, δ), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && tyBeq B r.A && kindLe r.k k && sameDep r.tenv r.ctx δ r.T T then
          some (.Apply (.UConst (nm s.name) (s.toDef D).ty) r.z)
        else none
      | _ => none
    | _, _ => none

variable [FunTyping] [FunCodes]

/-! ## They hold -/

section Sound
variable {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id} {C : Codes} {CT : DCodes}
  {E : List Binding} {M : SmtModel}

/-- What `leaf` gives of a term is true where it holds a value of its type. -/
def LeafOk (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes) (CT : DCodes)
    (E : List Binding) (M : SmtModel) (leaf : Leaf) : Prop :=
  ∀ r, RefHold D O Ps K C CT E M r → ∀ c ∈ leaf r, __smtx_model_eval M c = .Boolean true

/-- What `pr` gives of a predicate is true where the predicate holds, where its variables have
values whose lowerings the terms of `ctx` hold. -/
def PredOk (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes) (CT : DCodes)
    (E : List Binding) (M : SmtModel) (pr : PredTr) : Prop :=
  ∀ tenv ctx bs p, CtxOk D O Ps K C CT E M tenv ctx bs → O.holds Ps (.Env tenv bs) p = true →
    ∀ c ∈ pr tenv ctx p, __smtx_model_eval M c = .Boolean true

theorem LeafOk.append {l1 l2 : Leaf} (h1 : LeafOk D O Ps K C CT E M l1)
    (h2 : LeafOk D O Ps K C CT E M l2) : LeafOk D O Ps K C CT E M fun r => l1 r ++ l2 r := by
  intro r hr c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 r hr c hc
  · exact h2 r hr c hc

theorem predLeaf_ok (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {pr : PredTr}
    (h : PredOk D O Ps K C CT E M pr) : LeafOk D O Ps K C CT E M (predLeaf pr) := by
  rintro ⟨tenv, ctx, z, k, T, A, sr⟩ ⟨bs, hc, v, w, -, he, hA, hT, hV⟩ c hm
  unfold predLeaf at hm
  simp only at hc he hA hT hV hm
  split at hm
  · next y U p =>
    obtain ⟨hU, hp⟩ := typed_unfold hO hTW hT
    exact h tenv (⟨y, k, U, A, z, none⟩ :: ctx) (.Binding y v :: bs) p
      ⟨rfl, ⟨w, .none, he, hA, hU, hV⟩, hc⟩ hp c hm
  · cases hm

/-- The invariant of a value holds where the call of its function at a variable of that value
does. -/
theorem holds_call_of_invariant {PW : Program} (hTW : O.TypingWF PW) {P : Program} {f : Id}
    {args : List Ty} {tenv : List TypeBinding} {x : Id} {v : Value} {bs : List Binding}
    (h : O.invariant_holds P f args tenv v = true) :
    O.holds P (.Env tenv (.Binding x v :: bs)) (.FunctionInvocation f args [.Variable x]) = true :=
  hTW.answer_of_step (q := .holds P _ _) fun qa hqa => by
    obtain ⟨E, hE, _, hs⟩ := (hTW.true_detC (.invariant_holds P f args tenv v)
      (by simp [Question.IsExt]) h).unfold
    have hi := hs qa hqa.1 fun r γ e => hqa.2 r γ (hE r γ e)
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hi ⊢
    obtain ⟨fuel, r, hr⟩ := hi
    exact ⟨fuel, r, by simpa [eval_with, eval_list_with, lookup_var, env_vars, env_types] using hr⟩

theorem invLeaf_ok (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality}
    {ft : FunctionTypes} {pr : PredTr}
    (h : PredOk D O (.Program fns cs ss is fe ft) K C CT E M pr) :
    LeafOk D O (.Program fns cs ss is fe ft) K C CT E M (invLeaf ss pr) := by
  rintro ⟨tenv, ctx, z, k, T, A, sr⟩ ⟨bs, hc, v, w, -, hv⟩ c hm
  unfold invLeaf at hm
  simp only at hc hv hm
  split at hm
  · next s args =>
    split at hm
    · next s1 tps1 f eq1 hls =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hls', _, _, hi⟩ :=
        typed_unfold hO hTW hv.2.2.1
      rw [hls] at hls'
      cases hls'
      exact h tenv (⟨invVar, k, _, A, z, none⟩ :: ctx) (.Binding invVar v :: bs) _
        ⟨rfl, ⟨w, .none, hv⟩, hc⟩ (holds_call_of_invariant hTW (hi f rfl)) c hm
    · cases hm
  · cases hm

/-- Values have a type, in an environment, exactly when they have the same type that reads no
variable. -/
theorem has_type_sameClosed {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    {tenv : List TypeBinding} {T T' : Ty} (h : sameClosed tenv T T' = true)
    (bs bs' : List Binding) (v : Value) :
    O.has_type P (.Env tenv bs) v T = O.has_type P (.Env [] bs') v T' := by
  have hp := sameClosed_pairs h
  refine hTW.respecting (.has_type P (.Env tenv bs) v T) (.has_type P (.Env [] bs') v T')
    (.inr (Classes.Gen.step (QEquiv.QE.has_type (Equivalent.eqv_refl v)
      ⟨tenv, [], bs, bs', [], rfl, rfl, [], hp, ?_⟩)))
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  exact absurd (hm _ List.mem_cons_self) (by simp)

/-- Variables of the same value are related. -/
theorem equiv_lookup_of {x y : Id} {v : Value} : ∀ {bs bs' : List Binding},
    lookup_var bs x = .Ok v → lookup_var bs' y = .Ok v → equiv_lookup x bs y bs' = true
  | [], _, h, _ => by simp [lookup_var] at h
  | .Binding z u :: bs, bs', h, h' => by
    rw [equiv_lookup]
    by_cases hx : x = z
    · subst hx
      simp only [lookup_var, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h
      induction bs' with
      | nil => simp [lookup_var] at h'
      | cons b bs' ih =>
        obtain ⟨z, w⟩ := b
        rw [equiv_found]
        by_cases hy : y = z
        · subst hy
          simp only [lookup_var, ↓reduceDIte, Result.Ok.injEq] at h' ⊢
          subst h'
          exact Equivalent.eqv_refl _
        · simp only [lookup_var, hy, ↓reduceDIte] at h' ⊢
          exact ih h'
    · simp only [lookup_var, hx, ↓reduceDIte] at h ⊢
      exact equiv_lookup_of h h'

/-- The first variable of a context of a name has the value that the values of the context give the
name, that of its expression of the input. -/
theorem ctx_lookup {tenv : List TypeBinding} {x : Id} {c : CVar} : ∀ {ctx : List CVar}
    {bs : List Binding}, CtxOk D O Ps K C CT E M tenv ctx bs → ctx.find? (·.x == x) = some c →
      ∃ v, lookup_var bs x = .Ok v ∧ SrcOk O Ps E c.src v
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp [CtxOk] at h
  | c0 :: ctx, .Binding x0 v0 :: bs, ⟨hx, ⟨_, hs, _⟩, hr⟩, h => by
    subst hx
    rw [List.find?_cons] at h
    split at h
    · next hxe =>
      cases h
      exact ⟨v0, by rw [← beq_iff_eq.mp hxe]; simp [lookup_var], hs⟩
    · next hxe =>
      obtain ⟨v, h1, h2⟩ := ctx_lookup hr h
      have hne : ¬ x = c0.x := fun h => by simp [h] at hxe
      exact ⟨v, by simpa [lookup_var, hne] using h1, h2⟩

/-- The environment `Ed` gives the variables of the type of a typing symbol the values of the
expressions of the input that `δ` says, or there are no such variables. -/
def DepEnvOk (O : Oracle) (Ps : Program) (E : List Binding) (δ : Option (List (Id × Expr)))
    (Ed : List Binding) : Prop :=
  ∀ d, δ = some d → ∀ y v, InVal O Ps E (depSrc d y) v → lookup_var Ed y = .Ok v

/-- Values have a type, in an environment, exactly when they have the same type where its variables
have the same values. -/
theorem has_type_sameDep {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    {tenv : List TypeBinding} {ctx : List CVar} {bs Ed : List Binding}
    {δ : Option (List (Id × Expr))} {T T' : Ty} (h : sameDep tenv ctx δ T T' = true)
    (hc : CtxOk D O Ps K C CT E M tenv ctx bs) (hE : DepEnvOk O Ps E δ Ed) (v : Value) :
    O.has_type P (.Env tenv bs) v T = O.has_type P (.Env [] Ed) v T' := by
  unfold sameDep at h
  split at h
  · next ps heq =>
    have hp := pairTy_eq heq
    refine hTW.respecting (.has_type P (.Env tenv bs) v T) (.has_type P (.Env [] Ed) v T')
      (.inr (Classes.Gen.step (QEquiv.QE.has_type (Equivalent.eqv_refl v)
        ⟨tenv, [], bs, Ed, [], rfl, rfl, ps, hp, ?_⟩)))
    intro x y qs hq hm
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    have hxy := hm _ List.mem_cons_self
    cases δ with
    | none =>
      rw [pairsOk, List.isEmpty_iff] at h
      subst h
      cases hxy
    | some d =>
      rw [pairsOk] at h
      have hs := List.all_eq_true.mp h _ hxy
      simp only at hs
      split at hs
      case h_2 => cases hs
      next c hf =>

      obtain ⟨u, hu, hsr⟩ := ctx_lookup hc hf
      exact equiv_lookup_of hu (hE d rfl y u (hsr _ (srcBeq_eq hs)))
  · cases h

theorem typingLeaf_ok {PW : Program} (hTW : O.TypingWF PW) {G : Graph} {P : Program}
    {S : List Sig} {tys : List TypSym}
    (hG : ∀ g g0 k T δ, tys.find? (·.1 == g) = some (g0, k, T, δ) → ∃ gg Ed, G g = some gg ∧
      DepEnvOk O Ps E δ Ed ∧
      ∀ w, TypingOf O Ps K C (.Env [] Ed) k T w → gg [w] = .Ok (.BoolV true))
    (hcalls : CallsOk G O P D S 1 M) : LeafOk D O Ps K C CT E M (typingLeaf D S tys) := by
  rintro ⟨tenv, ctx, z, k, T, A, sr⟩ ⟨bs, hc, v, w, -, he, hA, hT, -⟩ c hm
  simp only at he hA hT
  obtain ⟨⟨g, k0, T0, δ0⟩, -, hm⟩ := List.mem_filterMap.mp hm
  simp only at hm
  split at hm
  · next g1 k1 T1 δ1 s hf hs =>
    split at hm
    · next B hB =>
      split at hm
      · next hok =>
        cases hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨hprop, hBA⟩, hk⟩, hsame⟩ := hok
        have hBA := tyBeq_eq _ _ hBA
        subst hBA
        have hsS := List.mem_of_find?_eq_some hs
        have hname : s.name = g := by simpa using List.find?_some hs
        obtain ⟨gg, Ed, hGg, hEd, hgg⟩ := hG _ _ _ _ _ hf
        rw [← hname] at hGg
        have hcall : fcall G O P 1 s.name [] [] [w] = .Ok (.BoolV true) := by
          rw [fcall_graph hGg (by decide)]
          exact hgg w ⟨v, by rw [← has_type_sameDep hTW hsame hc hEd]; exact hT.1,
            kindLe_sound hk hT.2⟩
        have hF : List.Forall₂ (HasV D) [w] (s.params.map Prod.snd) := by
          rw [hB]; exact .cons hA .nil
        have happ := hcalls.1 s hsS hprop [] [w] _ hF hcall
        rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) z)
            = spine (.UConst (nm s.name) (s.toDef D).ty) [z] from rfl,
          eval_spine M _ _ rfl]
        simp only [List.map_cons, List.map_nil, he]
        simp only [List.map_cons, List.map_nil] at happ
        rw [happ]
        rfl
      · cases hm
    · cases hm
  · cases hm

theorem or_true (hty : LogosTyping) (hwf : model_wf M) {a b : SmtTerm}
    (htb : __smtx_typeof (.or a b) = .Bool)
    (h : __smtx_model_eval M a = .Boolean true ∨ __smtx_model_eval M b = .Boolean true) :
    __smtx_model_eval M (.or a b) = .Boolean true := by
  obtain ⟨ha, hb⟩ := typeof_or_bool htb
  obtain ⟨x, hx⟩ := eval_bool hty hwf ha
  obtain ⟨y, hy⟩ := eval_bool hty hwf hb
  show __smtx_model_eval_or _ _ = _
  rw [hx, hy]
  rw [hx, hy] at h
  cases x <;> cases y <;> simp_all [__smtx_model_eval_or, native_or]

/-- A disjunction holds where one of its operands does. -/
theorem orAll_true (hty : LogosTyping) (hwf : model_wf M) {c : SmtTerm} :
    ∀ {G : List SmtTerm}, __smtx_typeof (orAll G c) = .Bool →
      ((∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ __smtx_model_eval M c = .Boolean true) →
      __smtx_model_eval M (orAll G c) = .Boolean true
  | [], _, h => by
    rcases h with ⟨g, hg, -⟩ | h
    · cases hg
    · exact h
  | g :: G, ht, h => by
    simp only [orAll, List.foldr] at ht ⊢
    have ht' : __smtx_typeof (orAll G c) = .Bool := (typeof_or_bool ht).2
    refine or_true hty hwf ht ?_
    rcases h with ⟨g', hg', hgt⟩ | h
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact .inl hgt
      · exact .inr (orAll_true hty hwf ht' (.inl ⟨g', hg', hgt⟩))
    · exact .inr (orAll_true hty hwf ht' (.inr h))

theorem leafClauses_sound (hty : LogosTyping) (hwf : model_wf M) {leaf : Leaf}
    (hl : LeafOk D O Ps K C CT E M leaf) {gs : List (List SmtTerm × TRef)}
    (hgs : GHold D O Ps K C CT E M gs) :
    ∀ c ∈ leafClauses leaf gs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨⟨G, r⟩, hgm, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨c0, hc0, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  · next htb =>
    cases hc
    exact orAll_true hty hwf htb ((hgs G r hgm).imp_right fun hr => hl r hr c0 hc0)
  · cases hc

theorem chosenClauses_sound (hty : LogosTyping) (hwf : model_wf M) (sc : Scan) :
    ∀ c ∈ chosenClauses sc, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨⟨S, T⟩, -, hc⟩ := List.mem_filterMap.mp hc
  simp only at hc
  split at hc
  · next h =>
    cases hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hST, htT⟩, hTN⟩, hcb⟩ := h
    refine or_true hty hwf hcb ?_
    obtain ⟨m, hm, hmt, hmc⟩ := set_of_term hty hwf hST
    by_cases hne : m = .default T (.Boolean false)
    · left
      show __smtx_model_eval_eq _ _ = _
      rw [hm, hne, eval_set_empty]
      exact Inox.Fresh.eval_eq_self _
    · right
      have hmem0 := choose_mem hwf.2.2.2 hmt hmc hne
      have hmem : __smtx_map_lookup m (__smtx_model_eval M (.map_diff S (.set_empty T))) =
          .Boolean true := by rw [eval_choose hm]; exact hmem0
      obtain ⟨hxt, hxc⟩ := hty.1 M (.map_diff S (.set_empty T)) hwf (by rw [htT]; exact hTN)
      rw [htT] at hxt
      obtain ⟨m', hm', -, hnot⟩ := minus_sub M.usortDom hmt hmc hxt hxc
      have hev : __smtx_model_eval M
          (.set_minus S (.set_singleton (.map_diff S (.set_empty T)))) = .Set m' := by
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [hm]
        conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
        exact hm'
      show __smtx_model_eval_not (__smtx_model_eval_eq _ _) = _
      rw [hev, hm]
      have : m' ≠ m := fun h => hnot (h ▸ hmem)
      simp [__smtx_model_eval_eq, native_veq, __smtx_model_eval_not, native_not, this]
  · cases hc

/-- The terms `rs` hold values of their types. -/
def RefsHold (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes) (CT : DCodes)
    (E : List Binding) (M : SmtModel) (rs : List TRef) : Prop := ∀ r ∈ rs, RefHold D O Ps K C CT E M r

/-- The clauses that typings give hold where the clauses `Cs` of the script hold and where the
typed terms hold values of their types, for every type: refinements, sets, bags, maps, tuples,
dependent tuples, datatypes, functions and type parameters, nested in any way. -/
theorem typingClauses_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    (hty : LogosTyping) (hwf : model_wf M) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    {leaf : Leaf} (hl : LeafOk D O (.Program fns cs ss is fe ft) K C CT E M leaf)
    {Cs ts : List SmtTerm} (hC : ∀ c ∈ Cs, __smtx_model_eval M c = .Boolean true)
    {dflts : List (SmtTerm × SmtTerm)} (hdf : DfltsOk M dflts) {rs : List TRef}
    (hrs : RefsHold D O (.Program fns cs ss is fe ft) K C CT E M rs) (n : Nat) :
    ∀ c ∈ typingClauses D cs ss K leaf n (scanOf Cs ts dflts) rs,
      __smtx_model_eval M c = .Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have h0 : GHold D O (.Program fns cs ss is fe ft) K C CT E M (rs.map fun r => ([], r)) := by
      intro G r hm
      obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm
      cases heq
      exact .inr (hrs _ hr')
    exact leafClauses_sound hty hwf hl (close_sound
      (fun r hr => steps_sound hO hTW hD hty hwf (constDefs_ok hty hwf hC) hdf hr) n _ _ h0 h0) c hc
  · exact chosenClauses_sound hty hwf _ c hc

end Sound

end Inox.TypedTerms
