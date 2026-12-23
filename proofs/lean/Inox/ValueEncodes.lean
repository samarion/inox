/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ClosureEncodes
import Inox.BagTyping

/-!
# Every value that checks has an encoding

`value_rel`: a value `v` of the input that checks at the type `t` (`value_checks`, which
`admissible` asks for, and so `has_type` at the types of functions) relates by `Rel`, at the kind of
`t`, to some value of the encoded program. Closures relate to their encodings (`closure_value_rel`),
with the values that they capture encoded in turn, bags to the encodings of their entries.

What `value_checks` doesn't say is assumed (`Ann`): the types that sets, maps, bags and datatypes
carry don't mix bags with the datatypes of the encoder, the entries of bags are distinct and of
positive multiplicities, as `has_type` asks, the
bodies of closures have no gaps (`gapFree`) in a signature that fits the program (`Fit`), with type
bindings that relate (`TysAt`), and propositions (the values of quantifiers) relate.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## Lists of values -/

theorem list_choose {α β : Type} {Q : α → β → Prop} : ∀ (xs : List α), (∀ x ∈ xs, ∃ y, Q x y) →
    ∃ ys : List β, xs.length = ys.length ∧ ∀ x y, (x, y) ∈ xs.zip ys → Q x y
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hl, hys⟩ := list_choose xs fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, by simp [hl], fun a b hab => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | hab
    · exact hy
    · exact hys a b hab

theorem entries_choose {Q : Value → Value → Prop} : ∀ (xs : List BagEntry),
    (∀ x n, BagEntry.BagEntry x n ∈ xs → ∃ y, Q x y) → ∃ ys, EntriesRel Q xs ys
  | [], _ => ⟨[], .nil⟩
  | .BagEntry x n :: xs, h => by
    obtain ⟨y, hy⟩ := h x n List.mem_cons_self
    obtain ⟨ys, hys⟩ := entries_choose xs fun z m hz => h z m (List.mem_cons_of_mem _ hz)
    exact ⟨_, .cons n hy hys⟩

theorem entriesRel_mem {Q : Value → Value → Prop} {xs ys : List BagEntry} (h : EntriesRel Q xs ys)
    {y : Value} {n : Int} (hy : BagEntry.BagEntry y n ∈ ys) : ∃ x, BagEntry.BagEntry x n ∈ xs := by
  induction h with
  | nil => simp at hy
  | cons m _ _ ih =>
    simp only [List.mem_cons, BagEntry.BagEntry.injEq] at hy ⊢
    rcases hy with ⟨rfl, rfl⟩ | hy
    · exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨x, hx⟩ := ih hy; exact ⟨x, .inr hx⟩

theorem canon_pos {E : Value → Value → Bool} {D : Value → Prop} :
    ∀ {xs : List BagEntry}, Canon E D xs → ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n
  | [], _, _, _, h => by simp at h
  | .BagEntry y m :: rest, h, x, n, hx => by
    obtain ⟨_, hm, _, hr⟩ := h
    simp only [List.mem_cons, BagEntry.BagEntry.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | hx
    · exact hm
    · exact canon_pos hr x n hx

/-- Entries of positive multiplicities whose elements are distinct, of a kind whose equality is
decided by `E` and that has no closures, are canonical: the converse of `canon_distinct`. -/
theorem canon_of_distinct {O : Oracle} (hO : O.Sound) {Q : Program} {K : Value → Prop}
    {E : Value → Value → Bool} (hE : KeyEq O Q K E) (hnc : ∀ v, K v → has_closure v = false)
    {fuel : Int} : ∀ {xs : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs → K x ∧ 0 < n) →
    distinct_values O Q fuel (bag_elems xs) = .Ok true → Canon E K xs
  | [], _, _ => trivial
  | .BagEntry x n :: rest, hk, hd => by
    have hx := hk x n List.mem_cons_self
    have hr : ∀ y m, BagEntry.BagEntry y m ∈ rest → K y ∧ 0 < m :=
      fun y m hy => hk y m (List.mem_cons_of_mem _ hy)
    have key : ∀ {ys : List BagEntry}, (∀ y m, BagEntry.BagEntry y m ∈ ys → K y ∧ 0 < m) →
        O.set_contains Q fuel (bag_elems ys) x = .Ok false → mult E ys x = 0 := by
      intro ys
      induction ys with
      | nil => intro _ _; rfl
      | cons e ys ih =>
        obtain ⟨y, m⟩ := e
        intro hy h
        have hy0 := hy y m List.mem_cons_self
        rw [hO.set_contains] at h
        simp only [bag_elems, hE.eq fuel y x hy0.1 hx.1] at h
        cases hyx : E y x with
        | true => simp [hyx] at h
        | false =>
          simp only [hyx, Bool.false_eq_true, ↓reduceDIte] at h
          simp only [mult, hyx, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun z k hz => hy z k (List.mem_cons_of_mem _ hz)) h
    simp only [bag_elems] at hd
    rw [distinct_values] at hd
    simp only [hnc x hx.1, Bool.false_eq_true, ↓reduceDIte] at hd
    cases hs : O.set_contains Q fuel (bag_elems rest) x with
    | Ok b =>
      cases b with
      | true => simp [hs] at hd
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceDIte] at hd
        exact ⟨hx.1, hx.2, key hr hs, canon_of_distinct hO hE hnc hr hd⟩
    | Stuck => simp [hs] at hd
    | OutOfFuel => simp [hs] at hd

/-- An existing encoded type of the type that a set or map carries. -/
theorem tyEnc_ex {N : Names} {t : Ty} (h : encTy N (erase t) = erase t ∨ noBag N (erase t) = true) :
    ∃ t', TyEnc N t t' := by
  rcases h with h | h
  · exact ⟨t, h.symm, .inl rfl, fun _ => rfl⟩
  · obtain ⟨t', -, ht'⟩ := tyEnc_right t h; exact ⟨t', ht'⟩

/-! ## What the checks of values give -/

section
variable {O : Oracle} {P : Program} {gt : List Instance}

private theorem all_check_mem {t : Ty} : ∀ {xs : List Value}, all_check O P gt t xs = true →
    ∀ x ∈ xs, value_checks O P gt t x = true
  | [], _, _, h => by simp at h
  | y :: ys, h, x, hx => by
    simp only [all_check, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact all_check_mem h.2 x hx

theorem bag_check_mem {t : Ty} : ∀ {xs : List BagEntry}, bag_check O P gt t xs = true →
    ∀ x n, BagEntry.BagEntry x n ∈ xs → value_checks O P gt t x = true
  | [], _, _, _, h => by simp at h
  | .BagEntry y m :: ys, h, x, n, hx => by
    simp only [bag_check, Bool.and_eq_true] at h
    simp only [List.mem_cons, BagEntry.BagEntry.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | hx
    · exact h.1
    · exact bag_check_mem h.2 x n hx

private theorem map_check_mem {k w : Ty} : ∀ {xs : List MapEntry}, map_check O P gt k w xs = true →
    ∀ a b, MapEntry.MapEntry a b ∈ xs → value_checks O P gt k a = true ∧ value_checks O P gt w b = true
  | [], _, _, _, h => by simp at h
  | .MapEntry y z :: ys, h, a, b, hx => by
    simp only [map_check, Bool.and_eq_true] at h
    simp only [List.mem_cons, MapEntry.MapEntry.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | hx
    · exact h.1
    · exact map_check_mem h.2 a b hx

theorem values_check_mem : ∀ {ts : List Ty} {xs : List Value}, values_check O P gt ts xs = true →
    ts.length = xs.length ∧ ∀ p ∈ ts.zip xs, value_checks O P gt p.1 p.2 = true
  | [], [], _ => ⟨rfl, by simp⟩
  | [], _ :: _, h => by simp [values_check] at h
  | _ :: _, [], h => by simp [values_check] at h
  | t :: ts, x :: xs, h => by
    simp only [values_check, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := values_check_mem h.2
    refine ⟨by simp [hl], fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact hr p hp

/-- The values that a closure captures check at the types of their values. -/
theorem captured_check_lookup {e : Expr} : ∀ {seen : List Id} {bs : List Binding},
    captured_check O P gt e seen bs = true → ∀ x v, mem_id x seen = false →
    occurs_free x e = true → lookup_var bs x = .Ok v →
    ∃ t, value_type O P gt v = some t ∧ value_checks O P gt (erase t) v = true
  | seen, [], _, x, v, _, _, hl => by simp [lookup_var] at hl
  | seen, .Binding y w :: rest, h, x, v, hs, hx, hl => by
    simp only [captured_check] at h
    have hs' : x ≠ y → mem_id x (y :: seen) = false := fun hxy => by
      simp [mem_id, hxy, hs]
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at h
      by_cases hxy : x = y
      · subst hxy
        simp only [lookup_var, ↓reduceDIte, Result.Ok.injEq] at hl; subst hl
        cases hw : value_type O P gt w with
        | none => simp [hw] at h
        | some t => simp only [hw] at h; exact ⟨t, rfl, h.1⟩
      · simp only [lookup_var, hxy, ↓reduceDIte] at hl
        exact captured_check_lookup h.2 x v (hs' hxy) hx hl
    · rename_i hc
      by_cases hxy : x = y
      · subst hxy; exact absurd ⟨hx, by simp [hs]⟩ hc
      · simp only [lookup_var, hxy, ↓reduceDIte] at hl
        exact captured_check_lookup h x v (hs' hxy) hx hl

theorem ctor_sort_of_field_types {cs : List Constructor} {ss : List ADTSort} {s c : Id}
    {tps fts : List Ty} (h : field_types cs ss s tps c = some fts) : ctor_sort cs c = some s := by
  unfold field_types at h
  unfold ctor_sort
  split at h
  · split at h
    · split at h
      · rename_i hs; rw [hs]
      · cases h
    · cases h
  · cases h

end

/-! ## The encodings of values -/

/-- What the encodings of values assume beyond `value_checks`, at the type `t` of the value. -/
inductive Ann (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig)
    (Te : Nat → Ty → Prop) (K : EncCfg) (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (is' : List Interpretation) (eqv : FunctionEquality) (ft : FunctionTypes)
    (gt : List Instance) : Ty → Value → Prop where
  | base (t : Ty) (v : Value) (h : base_value t v = true) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt t v
  | tuple (ts : List Ty) (xs : List Value)
      (h : ∀ p ∈ ts.zip xs, Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt p.1 p.2) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (.TupleType ts) (.TupleV xs)
  | adt (s : Id) (tps : List Ty) (c : Id) (vtps : List Ty) (xs : List Value)
      (hn : encTys N vtps = vtps ∨ noBags N vtps = true) (hg : K.gen s = true → noBags N vtps = true)
      (h : ∀ fts, field_types cs ss s tps c = some fts →
        ∀ p ∈ (erase_all fts).zip xs, Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt p.1 p.2) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (.ADTType s tps) (.ADTV c vtps xs)
  /-- Propositions, the values of quantifiers, which `enc` doesn't encode. -/
  | prop (e : Expr) (env : Env) (h : ∃ v', Rel O P N R E T0 Ko S .prop (.PropV e env) v') :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt .PropType (.PropV e env)
  | set (u t : Ty) (xs : List Value) (ht : encTy N (erase t) = erase t ∨ noBag N (erase t) = true)
      (h : ∀ x ∈ xs, Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt u x) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (.SetType u) (.SetV t xs)
  | bag (u t : Ty) (xs : List BagEntry) (hok : K.elemOk u = true)
      (ht : erase t = erase (T0 (K.bag (erase u))))
      (hp : ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n)
      (hd : ∃ fuel, distinct_values O (.Program fs cs ss is' eqv ft) fuel (bag_elems xs) = .Ok true)
      (h : ∀ x n, BagEntry.BagEntry x n ∈ xs → Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt u x) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (.BagType u) (.BagV t xs)
  | map (k w kt vt : Ty) (xs : List MapEntry) (d : Value)
      (hkt : encTy N (erase kt) = erase kt ∨ noBag N (erase kt) = true)
      (hvt : encTy N (erase vt) = erase vt ∨ noBag N (erase vt) = true)
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt k a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt w b)
      (hd : Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt w d) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (.MapType k w) (.MapV kt vt xs d)
  | refine (x : Id) (u : Ty) (p : Expr) (v : Value)
      (h : Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt u v) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (.RefinementType x u p) v
  | closure (ts : List Ty) (u : Ty) (ps : List Param) (b : Expr) (tys : List TypeBinding)
      (vars : List Binding) (hg : gapFree N K (.Lambda ps b) = true)
      (hbo : ∀ ctx, captured_ctx O (.Program fs cs ss is' eqv ft) gt (.Lambda ps b) [] vars = some ctx →
        bagsOk K (.Program fs cs ss is' eqv ft) gt (env_subst O tys) ctx (.Lambda ps b) = true)
      (hTy : TysAt O N Te T0 tys (encTBs N tys))
      (hF : Fit N S Te K cs ss gt (env_subst O tys))
      (hArg : S.cmpArgs (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
        ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
          (.tuple (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps))))))
      (h : ∀ x v t, occurs_free x (.Lambda ps b) = true → lookup_var vars x = .Ok v →
        value_type O (.Program fs cs ss is' eqv ft) gt v = some t →
        Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (erase t) v) :
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars))

section Main
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
  {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
  {gt : List Instance}

theorem base_rel (htp : ∀ a n, Rel O P N R E T0 Ko S (K.tparam a) (.IntV n) (.IntV n))
    {t : Ty} {v : Value} (h : base_value t v = true) :
    ∃ v', Rel O P N R E T0 Ko S (kindOf K t) v v' := by
  cases t <;> cases v <;> simp only [base_value, Bool.false_eq_true] at h <;> simp only [kindOf] <;>
    first
    | exact ⟨_, .int _⟩
    | exact ⟨_, .bool _⟩
    | exact ⟨_, .prim _ _ rfl⟩
    | exact ⟨_, htp _ _⟩

theorem tuple_rel : ∀ {ts : List Ty} {xs : List Value}, ts.length = xs.length →
    (∀ p ∈ ts.zip xs, ∃ v', Rel O P N R E T0 Ko S (kindOf K p.1) p.2 v') →
    ∃ xs', Rel O P N R E T0 Ko S (.tuple (kindsOf K ts)) (.TupleV xs) (.TupleV xs')
  | [], [], _, _ => ⟨[], .tupleNil⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, x :: xs, hl, h => by
    obtain ⟨x', hx⟩ := h (t, x) (by simp)
    obtain ⟨xs', hxs⟩ := tuple_rel (ts := ts) (xs := xs) (by simpa using hl)
      fun p hp => h p (by simp [hp])
    exact ⟨x' :: xs', .tupleCons hx hxs⟩

/-- Every value that checks has an encoding: a value of the encoded program that relates to it at
the kind of its type. -/
theorem value_rel (hC : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
      (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
        (substFields (kindsOf K tps) fs).map Prod.snd = kindsOf K fts))
    (hBK : ∀ t, K.elemOk t = true → BagKind S (K.bag (erase t)) (kindOf K t))
    (hKS : ∀ i, KeyEq O (.Program fs cs ss is' eqv ft) (Dom (R i)) (E i))
    (hKP : ∀ i, KeyRel O P (R i) (E i))
    (hkR : ∀ i v v', Rel O P N R E T0 Ko S (S.elemKind i) v v' → R i v v')
    (hO : O.Sound) (hnc : ∀ i v v', R i v v' → has_closure v = false)
    (htp : ∀ a n, Rel O P N R E T0 Ko S (K.tparam a) (.IntV n) (.IntV n))
    {t : Ty} {v : Value} (ha : Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt t v)
    (hc : value_checks O (.Program fs cs ss is' eqv ft) gt t v = true) :
    ∃ v', Rel O P N R E T0 Ko S (kindOf K t) v v' := by
  induction ha with
  | base t v h => exact base_rel htp h
  | tuple ts xs _ ih =>
    simp only [value_checks] at hc
    obtain ⟨hl, hcs⟩ := values_check_mem hc
    simp only [kindOf]
    obtain ⟨xs', h⟩ := tuple_rel (K := K) (O := O) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
      (Ko := Ko) (S := S) hl fun p hp => ih p hp (hcs p hp)
    exact ⟨_, h⟩
  | adt s tps c vtps xs hn hg _ ih =>
    simp only [value_checks] at hc
    cases hft : field_types cs ss s tps c with
    | none => simp [hft] at hc
    | some fts =>
      simp only [hft, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨-, hcs⟩ := hc
      obtain ⟨hl, hcs⟩ := values_check_mem hcs
      obtain ⟨xs', hxs⟩ := tuple_rel (K := K) (O := O) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
        (Ko := Ko) (S := S) hl fun p hp => ih fts hft p hp (hcs p hp)
      rw [kindsOf_erase] at hxs
      have hcf := hC c s tps fts (ctor_sort_of_field_types hft) hft
      simp only [kindOf]
      cases hgs : K.gen s
      · obtain ⟨fs', hs, hfs⟩ := hcf.1 hgs
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hfs] at hxs
        by_cases he : encTys N vtps = vtps
        · exact ⟨_, .adt hs hxs (.inl ⟨rfl, he⟩)⟩
        · exact ⟨_, .adt hs hxs (.inr ⟨rfl, hn.resolve_left he⟩)⟩
      · obtain ⟨fs', hs, hfs⟩ := hcf.2 hgs
        simp only [↓reduceIte]
        rw [← hfs] at hxs
        exact ⟨_, .app hs hxs rfl (hg hgs)⟩
  | prop e env h => exact h
  | set u t xs ht _ ih =>
    simp only [value_checks] at hc
    have hcs := all_check_mem hc
    obtain ⟨xs', hl, hxs⟩ := list_choose (Q := Rel O P N R E T0 Ko S (kindOf K u)) xs
      fun x hx => ih x hx (hcs x hx)
    obtain ⟨t', ht'⟩ := tyEnc_ex ht
    simp only [kindOf]
    exact ⟨_, .set t t' xs xs' hl hxs ht'⟩
  | bag u t xs hok ht hpos hdis _ ih =>
    simp only [value_checks] at hc
    have hcs := bag_check_mem hc
    obtain ⟨ys, hys⟩ := entries_choose (Q := R (K.bag (erase u))) xs fun x n hx => by
      obtain ⟨x', hx'⟩ := ih x n hx (hcs x n hx)
      refine ⟨x', ?_⟩
      rcases hBK u hok with h | h
      · rw [h] at hx'; cases hx'; assumption
      · rw [h] at hx'; exact hkR _ _ _ hx'
    have hcn : Canon (E (K.bag (erase u))) (Dom (R (K.bag (erase u)))) xs := by
      obtain ⟨fuel, hd⟩ := hdis
      refine canon_of_distinct (fuel := fuel) hO (hKS _) (fun v ⟨v', hv⟩ => (hnc _ v v' hv)) ?_ hd
      intro x n hx
      obtain ⟨x', hx'⟩ := ih x n hx (hcs x n hx)
      refine ⟨⟨x', ?_⟩, hpos x n hx⟩
      rcases hBK u hok with h | h
      · rw [h] at hx'; cases hx'; assumption
      · rw [h] at hx'; exact hkR _ _ _ hx'
    obtain ⟨c, args, he, hcc⟩ := encodeEntries_ctor (N := N) (encTy N (T0 (K.bag (erase u)))) ys
    have henc := enc_entries (N := N) (hKS (K.bag (erase u))) (hKP (K.bag (erase u)))
      (encTy N (T0 (K.bag (erase u)))) hys hcn
    have hto := treeOf_entries N (encTy N (T0 (K.bag (erase u)))) (xs := ys) fun y n hy => by
      obtain ⟨x, hx⟩ := entriesRel_mem hys hy
      exact Int.le_of_lt (canon_pos hcn x n hx)
    rw [he] at henc hto
    simp only [kindOf]
    exact ⟨_, .bag _ t xs c args hcn henc hcc ht hto⟩
  | map k w kt vt xs d hkt hvt _ _ _ ihk ihw ihd =>
    simp only [value_checks, Bool.and_eq_true] at hc
    have hcs := map_check_mem hc.1
    obtain ⟨xs', hl, hxs⟩ := list_choose
      (Q := fun e e' => match e, e' with
        | MapEntry.MapEntry a b, MapEntry.MapEntry a' b' =>
          Rel O P N R E T0 Ko S (kindOf K k) a a' ∧ Rel O P N R E T0 Ko S (kindOf K w) b b') xs
      fun e he => by
        obtain ⟨a, b⟩ := e
        obtain ⟨a', ha'⟩ := ihk a b he (hcs a b he).1
        obtain ⟨b', hb'⟩ := ihw a b he (hcs a b he).2
        exact ⟨MapEntry.MapEntry a' b', ha', hb'⟩
    obtain ⟨d', hd'⟩ := ihd hc.2
    obtain ⟨kt', hkt'⟩ := tyEnc_ex hkt
    obtain ⟨vt', hvt'⟩ := tyEnc_ex hvt
    simp only [kindOf]
    exact ⟨_, .map kt kt' vt vt' xs xs' d d' hl (fun a b a' b' h => (hxs _ _ h).1)
      (fun a b a' b' h => (hxs _ _ h).2) hd' hkt' hvt'⟩
  | refine x u p v _ ih =>
    simp only [value_checks] at hc
    simp only [kindOf]
    exact ih hc
  | closure ts u ps b tys vars hg hbo hTy hF hArg _ ih =>
    simp only [value_checks] at hc
    cases hvt : value_type O (.Program fs cs ss is' eqv ft) gt (.ClosureV ps b (.Env tys vars)) with
    | none => simp [hvt] at hc
    | some T =>
      simp only [hvt, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hTe, hcc⟩ := hc
      have hv := hvt
      simp only [value_type] at hvt
      cases hcx : captured_ctx O (.Program fs cs ss is' eqv ft) gt (.Lambda ps b) [] vars with
      | none => simp [hcx] at hvt
      | some ctx =>
        classical
        let f : Value → Value := fun w =>
          if h : ∃ w', Rel O P N R E T0 Ko S
              (kindOf K ((value_type O (.Program fs cs ss is' eqv ft) gt w).getD .UnitType)) w w' then
            h.choose else w
        have hf : ∀ x w t, occurs_free x (.Lambda ps b) = true → lookup_var vars x = .Ok w →
            value_type O (.Program fs cs ss is' eqv ft) gt w = some t →
            Rel O P N R E T0 Ko S (kindOf K t) w (f w) := by
          intro x w t hx hl hwt
          obtain ⟨t', hwt', hck⟩ := captured_check_lookup hcc x w rfl hx hl
          rw [hwt] at hwt'; cases hwt'
          have hex := ih x w t hx hl hwt hck
          rw [kindOf_erase] at hex
          have hex' : ∃ w', Rel O P N R E T0 Ko S
              (kindOf K ((value_type O (.Program fs cs ss is' eqv ft) gt w).getD .UnitType)) w w' := by
            rw [hwt]; exact hex
          have hfw : f w = hex'.choose := by
            simp only [f]; split
            · rfl
            · contradiction
          have hs := hex'.choose_spec
          rw [← hfw, hwt] at hs
          exact hs
        have hr := closure_value_rel hF hcx hv hg (hbo ctx hcx) hTy hArg f hf
        rw [← kindOf_erase, hTe, kindOf_erase] at hr
        exact ⟨_, hr⟩

/-- The values of bindings, as `g` makes those of each variable. -/
def encVarsBy (g : Id → Value → Value) : List Binding → List Binding
  | [] => []
  | .Binding x v :: rest => .Binding x (g x v) :: encVarsBy g rest

theorem lookup_encVarsBy (g : Id → Value → Value) {x : Id} {v : Value} :
    ∀ {vars : List Binding}, lookup_var vars x = .Ok v → lookup_var (encVarsBy g vars) x = .Ok (g x v)
  | [], h => by simp [lookup_var] at h
  | .Binding y w :: rest, h => by
    simp only [lookup_var, encVarsBy] at h ⊢
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceDIte, Result.Ok.injEq] at h ⊢; rw [h]
    · simp only [hxy, ↓reduceDIte] at h ⊢; exact lookup_encVarsBy g h

/-- An encoding of `v` at kind `k`, if there is one. -/
noncomputable def relEnc (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig)
    (k : Kind) (v : Value) : Value :=
  open Classical in
  if h : ∃ v', Rel O P N R E T0 Ko S k v v' then h.choose else v

theorem relEnc_rel {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
    {k : Kind} {v v' : Value} (h : Rel O P N R E T0 Ko S k v v') :
    Rel O P N R E T0 Ko S k v (relEnc O P N R E T0 Ko S k v) := by
  have hex : ∃ v', Rel O P N R E T0 Ko S k v v' := ⟨v', h⟩
  simp only [relEnc, hex, ↓reduceDIte]; exact hex.choose_spec

/-- The encodings of the captured values, at the kinds that `Γ` gives their variables. -/
noncomputable def capEnc (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig)
    (Γ : Id → Option Kind) (x : Id) (v : Value) : Value :=
  relEnc O P N R E T0 Ko S ((Γ x).getD .int) v

/-- A closure of a lambda with an `Encodes` derivation, whose captured values check at the types of
a context that gives their variables the kinds of `Γ`, relates to the closure of the encoding with
the encodings of the captured values. -/
theorem lambda_value_rel
    (hC : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
      (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
        (substFields (kindsOf K tps) fs).map Prod.snd = kindsOf K fts))
    (hBK : ∀ t, K.elemOk t = true → BagKind S (K.bag (erase t)) (kindOf K t))
    (hKS : ∀ i, KeyEq O (.Program fs cs ss is' eqv ft) (Dom (R i)) (E i))
    (hKP : ∀ i, KeyRel O P (R i) (E i))
    (hkR : ∀ i v v', Rel O P N R E T0 Ko S (S.elemKind i) v v' → R i v v')
    (hO : O.Sound) (hnc : ∀ i v v', R i v v' → has_closure v = false)
    (htp : ∀ a n, Rel O P N R E T0 Ko S (K.tparam a) (.IntV n) (.IntV n))
    {Te' : Nat → Ty → Prop} {cl u : Bool} {Γ : Id → Option Kind} {ps ps' : List Param}
    {body body' : Expr} {ks : List Kind} {k : Kind}
    (he : Encodes N S Te' cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) u)
    {tys tys' : List TypeBinding} {vars : List Binding} (hTy : TysAt O N Te' T0 tys tys')
    (hArg : S.cmpArgs ks = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps)))) (.tuple ks))
    {ctx : List Param} {gt : List Instance}
    (hΓ : ∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
      ∃ t, ctx_type ctx x = some t ∧ kindOf K t = kx)
    (hvals : ∀ x t, occurs_free x (.Lambda ps body) = true → ctx_type ctx x = some t →
      ∃ v, lookup_var vars x = .Ok v ∧
        value_checks O (.Program fs cs ss is' eqv ft) gt (erase t) v = true ∧
        Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (erase t) v) :
    Rel O P N R E T0 Ko S (.fn ks k) (.ClosureV ps body (.Env tys vars))
      (.ClosureV ps' body' (.Env tys' (encVarsBy (capEnc O P N R E T0 Ko S Γ) vars))) := by
  refine lambda_closure_rel he hTy hArg fun x kx hx hfree => ?_
  obtain ⟨t, ht, hk⟩ := hΓ x kx hx hfree
  obtain ⟨v, hl, hc, ha⟩ := hvals x t hfree ht
  have hex := value_rel hC hBK hKS hKP hkR hO hnc htp ha hc
  rw [kindOf_erase, hk] at hex
  refine ⟨v, _, hl, lookup_encVarsBy _ hl, ?_⟩
  obtain ⟨w, hw⟩ := hex
  simp only [capEnc, hx, Option.getD_some]; exact relEnc_rel hw

/-- `value_rel` for a value admitted at `t`, such as one that `has_type` gives at a type of
functions: it checks at `erase t` under some instances of the functions of the program. -/
theorem admitted_rel (hC : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
      (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
        (substFields (kindsOf K tps) fs).map Prod.snd = kindsOf K fts))
    (hBK : ∀ t, K.elemOk t = true → BagKind S (K.bag (erase t)) (kindOf K t))
    (hKS : ∀ i, KeyEq O (.Program fs cs ss is' eqv ft) (Dom (R i)) (E i))
    (hKP : ∀ i, KeyRel O P (R i) (E i))
    (hkR : ∀ i v v', Rel O P N R E T0 Ko S (S.elemKind i) v v' → R i v v')
    (hO : O.Sound) (hnc : ∀ i v v', R i v v' → has_closure v = false)
    (htp : ∀ a n, Rel O P N R E T0 Ko S (K.tparam a) (.IntV n) (.IntV n))
    {t : Ty} {v : Value} (hv : admitted O (.Program fs cs ss is' eqv ft) t v = true)
    (ha : ∀ gt, instances_ok (.Program fs cs ss is' eqv ft) gt gt = true →
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (erase t) v) :
    ∃ v', Rel O P N R E T0 Ko S (kindOf K t) v v' := by
  simp only [admitted, Bool.and_eq_true] at hv
  unfold admissible at hv
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hv
  obtain ⟨⟨gt, h1, h2⟩, -⟩ := hv
  rw [← kindOf_erase]
  exact value_rel hC hBK hKS hKP hkR hO hnc htp (ha gt h1) h2

end Main

end Inox.Encoded
