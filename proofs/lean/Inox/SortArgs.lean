/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SortTyping

/-!
# The values of sorts at refined type arguments

A sort whose fields are of its type parameters, such as `Option[T]` or `Either[A, B]`, may be used at refined
type arguments, such as `Option[{x : Int | 0 < x}]`, or at type arguments that hold bags. Its values at these
type arguments relate to those of the sort of the encoded program at the encodings of the type arguments where
the values of the type arguments do (`sortArgs_alike`), and a value of the sort at type arguments is of it at
other ones where the values of the first are of the second (`sortArgs_mono`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps Inox.Local

/-- The type parameter `a` of the type parameters `tps`, bound to the type arguments `args`. -/
theorem lookup_bind_idx {tenv : List TypeBinding} {a : Id} :
    ∀ {tps : List Id} {args : List Ty}, a ∈ tps → args.length = tps.length →
      ∃ A, args[tps.idxOf a]? = some A ∧
        lookup_type (bind_types tps args tenv) a = some (.TypeBinding a A tenv)
  | [], _, h, _ => by simp at h
  | _ :: _, [], _, hl => by simp at hl
  | b :: tps, A :: args, h, hl => by
    by_cases hab : a = b
    · subst hab
      exact ⟨A, by simp [List.idxOf_cons_self], by simp [bind_types, lookup_type]⟩
    · have h' : a ∈ tps := by simpa [hab] using h
      obtain ⟨A', h1, h2⟩ := lookup_bind_idx (tenv := tenv) h' (by simpa using hl)
      refine ⟨A', ?_, ?_⟩
      · have e : (b :: tps).idxOf a = tps.idxOf a + 1 := by
          simp [List.idxOf_cons, beq_iff_eq, Ne.symm hab]
        rw [e]
        simpa using h1
      · simp only [bind_types, lookup_type, hab, dite_false]
        exact h2

/-- The field `p` of a constructor, of the kind `f` in the signature, is of a type parameter of `tps`. -/
def ParamField (tps : List Id) (p : Param) (f : Id × Kind) : Prop :=
  ∃ a, paramTy p = .TypeParameter a ∧ a ∈ tps ∧ f.2 = .param (tps.idxOf a)

section
variable {O : Oracle} {Q : Program}

/-- The typing at a type parameter that the environment binds is that at the type that it binds it to. -/
theorem tparam_bound_det {tenv uenv : List TypeBinding} {a y : Id} {u : Ty}
    (hl : lookup_type tenv a = some (.TypeBinding y u uenv)) {vars : List Binding} {v : Value} {β : Bool} :
    O.Det (.has_type Q (.Env tenv vars) v (.TypeParameter a)) β ↔ O.Det (.has_type Q (.Env uenv []) v u) β :=
  ⟨fun h => h.of_rhs fun qa => (Oracle.rhsWith_tparam (env := .Env tenv vars) qa hl).symm,
    fun h => h.of_rhs fun qa => Oracle.rhsWith_tparam (env := .Env tenv vars) qa hl⟩

end

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- A field of a type parameter, which the environments bind to types whose values relate. -/
theorem tparam_field_below (hO : O.Sound) {tys tys' : List TypeBinding} {a y y' : Id} {A A' : Ty} {k : Kind}
    (hS : lookup_type tys a = some (.TypeBinding y A [])) (hP : lookup_type tys' a = some (.TypeBinding y' A' []))
    (hA : TypedAlike O Ps P N R E T0 S [] [] A A' k) (n : Nat) :
    FieldBelow O Ps P N R E T0 S tys tys' (.TypeParameter a) (.TypeParameter a) k n := by
  have dS := fun vars v β => tparam_bound_det (O := O) (Q := Ps) (vars := vars) (v := v) (β := β) hS
  have dP := fun vars v β => tparam_bound_det (O := O) (Q := P) (vars := vars) (v := v) (β := β) hP
  refine ⟨fun v _ => ⟨_, fun vars => (dS vars v _).2 (hO.det_answer (hA.wfS [] v))⟩,
    fun v _ => ⟨_, fun vars => (dP vars v _).2 (hO.det_answer (hA.wfP [] v))⟩,
    fun v _ ht => ?_, fun v _ ht => ?_⟩
  · obtain ⟨v', h1, h2⟩ := hA.fwd [] [] v (hO.det ((dS [] v _).1 (ht [])))
    exact ⟨v', fun vars => (dP vars v' _).2 (hO.det_true (hA.wfP [] v') h1), h2⟩
  · obtain ⟨v', h1, h2⟩ := hA.back [] [] v (hO.det ((dP [] v _).1 (ht [])))
    exact ⟨v', fun vars => (dS vars v' _).2 (hO.det_true (hA.wfS [] v') h1), h2⟩

/-- The values of the type arguments `args`, `args'` relate at the kinds `ks`. -/
def ArgsAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (args args' : List Ty) (ks : List Kind) : Prop :=
  ∀ (j : Nat) A A' k, args[j]? = some A → args'[j]? = some A' → ks[j]? = some k →
    TypedAlike O Ps P N R E T0 S [] [] A A' k

/-- The fields of type parameters of a constructor, at type arguments whose values relate. -/
theorem params_fields_below (hO : O.Sound) {tps : List Id} {args args' : List Ty} {ks : List Kind}
    (hl : args.length = tps.length) (hl' : args'.length = tps.length) (hk : ks.length = tps.length)
    (ha : ArgsAlike O Ps P N R E T0 S args args' ks) (n : Nat) :
    ∀ {ps : List Param} {fs : List (Id × Kind)}, List.Forall₂ (ParamField tps) ps fs →
      FieldsBelow O Ps P N R E T0 S (bind_types tps args []) (bind_types tps args' []) ps ps
        ((substFields ks fs).map Prod.snd) n := by
  intro ps fs h
  -- each field
  have field : ∀ {p f}, ParamField tps p f →
      FieldBelow O Ps P N R E T0 S (bind_types tps args []) (bind_types tps args' []) (paramTy p) (paramTy p)
        (substKind ks f.2) n := fun {p f} ⟨a, hp, ha', hf⟩ => by
    obtain ⟨A, h1, h2⟩ := lookup_bind_idx (tenv := []) ha' hl
    obtain ⟨A', h1', h2'⟩ := lookup_bind_idx (tenv := []) ha' hl'
    have hj : tps.idxOf a < ks.length := by rw [hk]; exact List.idxOf_lt_length_of_mem ha'
    obtain ⟨k, hk'⟩ : ∃ k, ks[tps.idxOf a]? = some k := ⟨_, List.getElem?_eq_getElem hj⟩
    have e : substKind ks f.2 = k := by rw [hf]; simp [substKind, hk']
    rw [hp, e]
    exact tparam_field_below hO h2 h2' (ha _ _ _ _ h1 h1' hk') n
  induction h with
  | nil =>
    refine ⟨by simp, by simp, fun vs _ h => ?_, fun vs _ h => ?_⟩ <;> cases h <;>
      exact ⟨[], .nil, .tupleNil⟩
  | @cons p f ps fs hp _ ih =>
    have h := field hp
    obtain ⟨i1, i2, i3, i4⟩ := ih
    simp only [substFields, List.map_cons, List.map_map] at i3 i4 ⊢
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun vs hs hv => ?_, fun vs hs hv => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact h.steadyS
      · exact i1 q hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact h.steadyP
      · exact i2 q hq
    · cases hv with
      | cons hv hvs =>
        obtain ⟨v', h1, h2⟩ := h.fwd _ (hs _ List.mem_cons_self) hv
        obtain ⟨vs', h3, h4⟩ := i3 _ (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hvs
        exact ⟨v' :: vs', .cons h1 h3, .tupleCons h2 h4⟩
    · cases hv with
      | cons hv hvs =>
        obtain ⟨v', h1, h2⟩ := h.back _ (hs _ List.mem_cons_self) hv
        obtain ⟨vs', h3, h4⟩ := i4 _ (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hvs
        exact ⟨v' :: vs', .cons h1 h3, .tupleCons h2 h4⟩

/-- The sort `s` of the signature, without an invariant, has the type parameters `tps`, and its constructors,
of the kinds `fs`, have fields of these type parameters (`ParamField`). -/
def ParamSort (S : Sig) (s : Id) (tps : List Id) : Prop :=
  ∃ ctors, S.sorts s = some (tps, ctors) ∧ S.invs s = none ∧
    ∀ c ps, (c, ps) ∈ ctors → ∃ fs, S.pctors c = some (s, fs) ∧ List.Forall₂ (ParamField tps) ps fs

/-- The values of a sort whose fields are of its type parameters, at type arguments `args` of the input and
`args'` of the encoded program, whose values relate, relate to each other. -/
theorem sortArgs_alike (hO : O.Sound) (hsS : SortsIn S.sorts S.invs Ps) (hsP : SortsIn S.sorts S.invs P)
    {s : Id} {tps : List Id} (hs : ParamSort S s tps) {args args' : List Ty} {ks : List Kind}
    (hl : args.length = tps.length) (hl' : args'.length = tps.length) (hk : ks.length = tps.length)
    (he : erase_all args' = encTys N (erase_all args)) (hn : noBags N (erase_all args) = true)
    (ha : ArgsAlike O Ps P N R E T0 S args args' ks) :
    TypedAlike O Ps P N R E T0 S [] [] (.ADTType s args) (.ADTType s args') (.app s ks) := by
  obtain ⟨ctors, hd, hi, hc⟩ := hs
  cases Ps with
  | Program _ csS ssS _ _ _ =>
  cases P with
  | Program _ csP ssP _ _ _ =>
  obtain ⟨sS, cS, cS'⟩ := hsS s tps ctors hd
  obtain ⟨sP, cP, cP'⟩ := hsP s tps ctors hd
  have ctor : ∀ {cs c ps}, (∀ c c' ps, lookup_ctor cs c = .Ok (.Constructor c' s ps) → (c, ps) ∈ ctors) →
      (∃ c1, lookup_ctor cs c = .Ok (.Constructor c1 s ps)) → (c, ps) ∈ ctors :=
    fun {cs c ps} h ⟨c1, h1⟩ => h c c1 ps h1
  refine TypedAlike.of_below hO fun n => ?_
  cases n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n =>
  refine sort_below_at hO ⟨_, _, sS⟩ ⟨_, _, sP⟩ he hn (fun {c ps} hcd => ?_) (fun c ps hcd => ?_)
    (fun g hg => by rw [hi] at hg; cases hg)
  · have hm := ctor cS' hcd
    obtain ⟨fs, hf, hfs⟩ := hc c ps hm
    exact ⟨ps, _, ⟨_, cP c ps hm⟩, .inr ⟨fs, ks, rfl, hf, rfl⟩,
      params_fields_below hO hl hl' hk ha n hfs⟩
  · exact ⟨ps, _, cS c ps (ctor cP' hcd)⟩

/-- A value of a sort whose fields are of its type parameters, at the type arguments `args`, is of it at type
arguments `args'` of the same erasure where the values of each type argument of `args` are of that of
`args'`. -/
theorem sortArgs_mono (hO : O.Sound) {Q : Program} {S : Sig} (hsQ : SortsIn S.sorts S.invs Q)
    {s : Id} {tps : List Id} (hs : ParamSort S s tps) {args args' : List Ty}
    (hl : args.length = tps.length) (hl' : args'.length = tps.length)
    (he : erase_all args' = erase_all args)
    (hw : ∀ (j : Nat) A, args[j]? = some A → ∀ v, O.WF (.has_type Q (.Env [] []) v A))
    (hw' : ∀ (j : Nat) A, args'[j]? = some A → ∀ v, O.WF (.has_type Q (.Env [] []) v A))
    (ha : ∀ (j : Nat) A A', args[j]? = some A → args'[j]? = some A' → ∀ v,
      O.has_type Q (.Env [] []) v A = true → O.has_type Q (.Env [] []) v A' = true)
    (vars : List Binding) (v : Value) (hv : O.has_type Q (.Env [] vars) v (.ADTType s args) = true) :
    O.has_type Q (.Env [] vars) v (.ADTType s args') = true := by
  obtain ⟨ctors, hd, hi, hc⟩ := hs
  have sQ := hsQ
  cases Q with
  | Program fns cs ss is eqs ft =>
  obtain ⟨sS, cS, cS'⟩ := sQ s tps ctors hd
  have ctor : ∀ {c ps}, CtorDef (.Program fns cs ss is eqs ft) c s ps → (c, ps) ∈ ctors :=
    fun {c ps} ⟨c1, h1⟩ => cS' c c1 ps h1
  -- the typings at the fields
  have steady : ∀ {args : List Ty}, args.length = tps.length → (∀ (j : Nat) A, args[j]? = some A → ∀ v,
      O.WF (.has_type (.Program fns cs ss is eqs ft) (.Env [] []) v A)) →
      FieldsSteady O (.Program fns cs ss is eqs ft) s tps args (sizeOf v) := fun {args} hl hw c ps hcd p hp w _ => by
    obtain ⟨fs, -, hfs⟩ := hc c ps (ctor hcd)
    have mem : ∀ {ps fs}, List.Forall₂ (ParamField tps) ps fs → ∀ p ∈ ps, ∃ f, ParamField tps p f := by
      intro ps fs h
      induction h with
      | nil => simp
      | cons h _ ih => exact fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ ⟨_, h⟩) (ih q)
    obtain ⟨f, a, hpa, ha', -⟩ := mem hfs p hp
    obtain ⟨A, h1, h2⟩ := lookup_bind_idx (tenv := []) ha' hl
    rw [hpa]
    exact ⟨_, fun vars => (tparam_bound_det h2).2 (hO.det_answer (hw _ _ h1 w))⟩
  have inv : ∀ {args} n, InvsWF O (.Program fns cs ss is eqs ft) s tps args (S.invs s) n :=
    fun _ g hg => by rw [hi] at hg; cases hg
  obtain ⟨c, ps, vs, rfl, hcd, hvs, -⟩ :=
    (sort_iff hO ⟨_, _, sS⟩ (steady hl hw) (inv _) vars (Nat.lt_succ_self _)).2 hv
  rw [← he]
  refine hO.det (sort_true hO ⟨_, _, sS⟩ hcd ?_ (fun g hg => by rw [hi] at hg; cases hg) vars)
  obtain ⟨fs, -, hfs⟩ := hc c ps (ctor hcd)
  have fields : ∀ {ps fs vs}, List.Forall₂ (ParamField tps) ps fs →
      FieldsTyped O (.Program fns cs ss is eqs ft) tps args vs ps →
      FieldsTyped O (.Program fns cs ss is eqs ft) tps args' vs ps := by
    intro ps fs vs h hvs
    induction h generalizing vs with
    | nil => cases hvs; exact .nil
    | @cons p f ps fs hp _ ih =>
      cases hvs with
      | @cons w _ vs _ hw0 hvs =>
      refine .cons ?_ (ih hvs)
      obtain ⟨a, hpa, ha', -⟩ := hp
      obtain ⟨A, h1, h2⟩ := lookup_bind_idx (tenv := []) ha' hl
      obtain ⟨A', h1', h2'⟩ := lookup_bind_idx (tenv := []) ha' hl'
      have hw0 : Typed O _ _ w (.TypeParameter a) := hpa ▸ hw0
      show Typed O _ _ w (paramTy p)
      rw [hpa]
      have hA := hO.det ((tparam_bound_det h2).1 (hw0 []))
      exact fun vars => (tparam_bound_det h2').2 (hO.det_true (hw' _ _ h1' w) (ha _ _ _ h1 h1' w hA))
  exact fields hfs hvs

end

end Inox.Encoded
