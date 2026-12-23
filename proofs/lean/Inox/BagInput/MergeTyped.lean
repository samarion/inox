/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.ClosedTyping
import Inox.Canon
import Inox.ExprEq
import Inox.Equivalent

/-!
# The interpretation of the function of merges is typed

The encoder of merges of maps declares an uninterpreted function of a set `mask` and two maps
`map1` and `map2` whose result `map` is refined by
`(forall ((x K)) (= (select map x) (ite (member x mask) (select map1 x) (select map2 x))))`, and
interprets it as the merge `(map.merge mask map1 map2)`. This file proves that this interpretation
is typed as `InputRead.InterpsTyped` asks (`mergeInterp_typed`): the closure that it is, at the
type of the function, is a function value of that type for `FunTyped`, and Inox types it so.

The keys and the values are of types whose typing and equality the shape of a value decides
(`keyTy`): integers, Booleans, the unit, characters, reals, strings, bit-vectors, floating-point
numbers, rounding modes, and type parameters that the environment doesn't bind, whose values are
integers. The type that the quantifier ranges over may be another such type, whose values are
of the type of the keys (`subKey`), such as a type parameter where the keys are integers.
-/

namespace Inox.BagInput.MergeTyped

open Inox.Semantics Inox.Joined Inox.Simplified
open Classical

variable {O : Oracle}

/-! ## Types decided by the shape of their values -/

/-- The types of keys and values whose typing and equality the shape of a value decides, in an
environment without type bindings: primitive types and type parameters. -/
def keyTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | _ => false

/-- The values of a type of `keyTy`, as Inox types them without type bindings. -/
def keyOk : Ty → Value → Bool
  | .TypeParameter a, .GenericV b _ => decide (a = b)
  | .TypeParameter _, _ => false
  | t, v => prim_has_type v t

/-- The values of the shape of the values of a type of `keyTy`, which the equality of the
semantics compares as values. -/
def kindOk : Ty → Value → Bool
  | .IntegerType, .IntV _ | .TypeParameter _, .GenericV _ _ | .BooleanType, .BoolV _
  | .UnitType, .UnitV | .CharType, .CharV _ | .RealType, .RealV _ _ | .StringType, .StringV _
  | .BVType _ _, .BVV _ _ _ | .FPType _ _, .FPV _ _ _ | .RoundingModeType, .RoundingModeV _ => true
  | _, _ => false

/-- The type `s` of the bound variable of the predicate has values of the shape of those of the
type `t` of the keys: both are of `keyTy`, of the same shape. -/
def subKey (s t : Ty) : Bool :=
  match s, t with
  | .IntegerType, .IntegerType | .TypeParameter _, .TypeParameter _
  | .BooleanType, .BooleanType | .UnitType, .UnitType | .CharType, .CharType
  | .RealType, .RealType | .StringType, .StringType | .BVType _ _, .BVType _ _
  | .FPType _ _, .FPType _ _ | .RoundingModeType, .RoundingModeType => true
  | _, _ => false

theorem keyOk_kind {t : Ty} {v : Value} (ht : keyTy t = true) (h : keyOk t v = true) :
    kindOk t v = true := by
  cases t <;> cases v <;> simp_all [keyTy, keyOk, kindOk, prim_has_type]

theorem ofTy_kind {cs : List Constructor} {ss : List ADTSort} {t : Ty} {v : Value}
    (ht : keyTy t = true) (h : OfTy cs ss t v) : kindOk t v = true := by
  cases h <;> simp_all [keyTy, kindOk]

theorem subKey_keyOk {s t : Ty} {v : Value} (h : subKey s t = true) (hv : keyOk s v = true) :
    kindOk t v = true := by
  cases s <;> cases t <;> cases v <;> simp_all [subKey, keyOk, kindOk, prim_has_type]

theorem subKey_keyTy {s t : Ty} (h : subKey s t = true) : keyTy s = true ∧ keyTy t = true := by
  cases s <;> cases t <;> simp_all [subKey, keyTy]

theorem declared_key {ss : List ADTSort} {t : Ty} (ht : keyTy t = true) : declared_type ss t = true := by
  cases t <;> simp_all [keyTy, declared_type]

theorem fo_type_key {ss : List ADTSort} {es : List Id} {t : Ty} (ht : keyTy t = true) :
    fo_type ss es t = true := by
  cases t <;> simp_all [keyTy, fo_type]

/-- The bound variable of the predicate, of the type `s`, may range over the keys of the type `K`: it
has values of their shape, or the functions are partial, whose quantifiers skip the values at which
their bodies are stuck, as at values that aren't comparable with the keys. -/
def BinderOk (P : Program) (s K : Ty) : Prop :=
  keyTy s = true ∧ (subKey s K = true ∨ partialFns P = true)

theorem erase_key {t : Ty} (ht : keyTy t = true) : erase t = t := by
  cases t <;> simp_all [keyTy, erase]

theorem contains_function_kind {t : Ty} {v : Value} (h : kindOk t v = true) : contains_function v = false := by
  cases t <;> cases v <;> simp_all [kindOk, contains_function]

theorem eqPrim_kind {t : Ty} {a b : Value} (ha : kindOk t a = true) (hb : kindOk t b = true) :
    eqPrim a = eqPrim b := by
  cases t <;> cases a <;> cases b <;> simp_all [kindOk, eqPrim]

/-- The equality of the semantics compares values of one shape as values. -/
theorem value_eq_kind (hO : O.Sound) {P : Program} {f : Int} {t : Ty} {a b : Value}
    (ha : kindOk t a = true) (hb : kindOk t b = true) :
    O.value_eq P f a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases t <;> cases a <;> cases b <;> simp_all [kindOk]

/-- The shape of a scalar, from 1; 0 for the other values. -/
def shape : Value → Nat
  | .IntV _ => 1 | .BoolV _ => 2 | .UnitV => 3 | .CharV _ => 4 | .RealV _ _ => 5
  | .StringV _ => 6 | .BVV _ _ _ => 7 | .FPV _ _ _ => 8 | .RoundingModeV _ => 9
  | .GenericV _ _ => 10 | _ => 0

/-- The shape of the values of a type of `keyTy`. -/
def tyShape : Ty → Nat
  | .IntegerType => 1 | .BooleanType => 2 | .UnitType => 3 | .CharType => 4 | .RealType => 5
  | .StringType => 6 | .BVType _ _ => 7 | .FPType _ _ => 8 | .RoundingModeType => 9
  | .TypeParameter _ => 10 | _ => 0

theorem shape_kind {t : Ty} {v : Value} (h : kindOk t v = true) :
    shape v = tyShape t ∧ 0 < shape v := by
  unfold kindOk at h; split at h <;> simp_all [shape, tyShape]

theorem subKey_shape {s t : Ty} (hs : keyTy s = true) (h : subKey s t = false) :
    tyShape s ≠ tyShape t := by
  cases s <;> simp only [keyTy, Bool.false_eq_true] at hs <;> cases t <;>
    simp_all [subKey, tyShape]

/-- The equality of the semantics is stuck at scalars of two shapes. -/
theorem value_eq_other (hO : O.Sound) {P : Program} {f : Int} {s t : Ty} {a b : Value}
    (hs : keyTy s = true) (h : subKey s t = false) (ha : kindOk t a = true) (hb : keyOk s b = true) :
    O.value_eq P f a b = .Stuck := by
  obtain ⟨ea, pa⟩ := shape_kind ha
  obtain ⟨eb, pb⟩ := shape_kind (keyOk_kind hs hb)
  have hne : shape a ≠ shape b := by rw [ea, eb]; exact (subKey_shape hs h).symm
  rw [hO.value_eq]
  cases a <;> simp only [shape, Nat.lt_irrefl] at pa <;> cases b <;> simp_all [shape]

/-- Inox types the values of a type of `keyTy` by their shape, without type bindings. -/
theorem det_key {P : Program} {vars : List Binding} {t : Ty} (ht : keyTy t = true) (v : Value) :
    O.Det (.has_type P (.Env [] vars) v t) (keyOk t v) :=
  Oracle.Det.step fun _ _ => by
    cases t <;> simp_all [keyTy, Oracle.rhsWith, keyOk, env_types, lookup_type]
    cases v <;> rfl

/-! ## Merges of entries with keys of one shape -/

/-- The key of an entry. -/
def ekey : MapEntry → Value
  | .MapEntry k _ => k

/-- The value of an entry. -/
def eval' : MapEntry → Value
  | .MapEntry _ v => v

/-- The value of the first entry of the key `x`, with the default `d`. -/
noncomputable def lookD (x d : Value) : List MapEntry → Value
  | [] => d
  | .MapEntry k v :: rest => if k = x then v else lookD x d rest

/-- The entries without the first one of the key `x`. -/
noncomputable def removeD (x : Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: rest => if k = x then rest else .MapEntry k v :: removeD x rest

/-- The entries without those of the keys of `ks`. -/
noncomputable def withoutD (ks : List Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: rest =>
    if k ∈ ks then withoutD ks rest else .MapEntry k v :: withoutD ks rest

/-- The entries `acc` where each key of `ks` has its value in `xs`, with the default `d`. -/
noncomputable def takeD : List MapEntry → List Value → List MapEntry → Value → List MapEntry
  | acc, [], _, _ => acc
  | acc, k :: ks, xs, d => takeD (.MapEntry k (lookD k d xs) :: removeD k acc) ks xs d

/-- The keys of the entries are of the shape of the values of `t`. -/
def KindKeys (t : Ty) (es : List MapEntry) : Prop := ∀ e ∈ es, kindOk t (ekey e) = true

theorem map_keys_eq : ∀ es : List MapEntry, map_keys es = es.map ekey
  | [] => rfl
  | .MapEntry _ _ :: es => by simp [map_keys, ekey, map_keys_eq es]

theorem mem_removeD {x : Value} {e : MapEntry} : ∀ {es : List MapEntry}, e ∈ removeD x es → e ∈ es
  | [], h => h
  | .MapEntry k v :: rest, h => by
    simp only [removeD] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_removeD h)

theorem mem_withoutD {ks : List Value} {e : MapEntry} :
    ∀ {es : List MapEntry}, e ∈ withoutD ks es → e ∈ es ∧ ekey e ∉ ks
  | [], h => by simp [withoutD] at h
  | .MapEntry k v :: rest, h => by
    simp only [withoutD] at h
    split at h
    · exact (mem_withoutD h).imp (List.mem_cons_of_mem _) id
    · next hk =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, by simpa [ekey] using hk⟩
      · exact (mem_withoutD h).imp (List.mem_cons_of_mem _) id

theorem mem_takeD {xs : List MapEntry} {d : Value} {e : MapEntry} :
    ∀ {acc : List MapEntry} {ks : List Value}, e ∈ takeD acc ks xs d →
      e ∈ acc ∨ ∃ k ∈ ks, e = .MapEntry k (lookD k d xs)
  | acc, [], h => .inl h
  | acc, k :: ks, h => by
    simp only [takeD] at h
    rcases mem_takeD h with h | ⟨k', hk', rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨k, List.mem_cons_self, rfl⟩
      · exact .inl (mem_removeD h)
    · exact .inr ⟨k', List.mem_cons_of_mem _ hk', rfl⟩

theorem lookD_cases (x d : Value) : ∀ es : List MapEntry,
    lookD x d es = d ∨ ∃ k, MapEntry.MapEntry k (lookD x d es) ∈ es
  | [] => .inl rfl
  | .MapEntry k v :: rest => by
    simp only [lookD]
    split
    · exact .inr ⟨k, List.mem_cons_self⟩
    · rcases lookD_cases x d rest with h | ⟨k', h⟩
      · exact .inl h
      · exact .inr ⟨k', List.mem_cons_of_mem _ h⟩

theorem lookD_removeD {x k d : Value} (h : k ≠ x) :
    ∀ es : List MapEntry, lookD x d (removeD k es) = lookD x d es
  | [] => rfl
  | .MapEntry k' v :: rest => by
    simp only [removeD]
    by_cases hk : k' = k
    · subst hk; simp [lookD, h]
    · simp [hk, lookD, lookD_removeD h rest]

theorem lookD_withoutD {x d : Value} {ks : List Value} (hx : x ∉ ks) :
    ∀ es : List MapEntry, lookD x d (withoutD ks es) = lookD x d es
  | [] => rfl
  | .MapEntry k v :: rest => by
    simp only [withoutD]
    by_cases hk : k ∈ ks
    · have hkx : k ≠ x := fun e => hx (e ▸ hk)
      simp [hk, lookD, hkx, lookD_withoutD hx rest]
    · simp [hk, lookD, lookD_withoutD hx rest]

theorem lookD_takeD {x d d' : Value} {xs : List MapEntry} :
    ∀ (acc : List MapEntry) (ks : List Value),
      lookD x d' (takeD acc ks xs d) = if x ∈ ks then lookD x d xs else lookD x d' acc
  | acc, [] => by simp [takeD]
  | acc, k :: ks => by
    simp only [takeD, lookD_takeD _ ks, List.mem_cons]
    by_cases hx : x ∈ ks
    · simp [hx]
    · by_cases hk : k = x
      · subst hk; simp [lookD]
      · simp [hx, lookD, hk, Ne.symm hk, lookD_removeD hk]

/-- The value of a key in the merge: that in the first map where the key is in the set, else
that in the second. -/
theorem lookD_merge (x d1 d2 : Value) (ks : List Value) (xs ys : List MapEntry) :
    lookD x d2 (takeD (withoutD ks ys) ks xs d1) =
      if x ∈ ks then lookD x d1 xs else lookD x d2 ys := by
  rw [lookD_takeD]
  by_cases hx : x ∈ ks
  · simp [hx]
  · simp [hx, lookD_withoutD hx]

theorem keys_removeD (x : Value) : ∀ es : List MapEntry,
    (removeD x es).map ekey = (es.map ekey).erase x
  | [] => rfl
  | .MapEntry k v :: rest => by
    simp only [removeD]
    by_cases hk : k = x
    · subst hk; simp [ekey]
    · simp [hk, ekey, keys_removeD x rest]

theorem nodup_withoutD {ks : List Value} : ∀ {es : List MapEntry}, (es.map ekey).Nodup →
    ((withoutD ks es).map ekey).Nodup
  | [], _ => by simp [withoutD]
  | .MapEntry k v :: rest, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [withoutD]
    split
    · exact nodup_withoutD h.2
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_withoutD h.2⟩
      obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
      exact h.1 (hek ▸ List.mem_map_of_mem (mem_withoutD he).1)

theorem nodup_takeD {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value}, (acc.map ekey).Nodup →
      ((takeD acc ks xs d).map ekey).Nodup
  | acc, [], h => h
  | acc, k :: ks, h => by
    simp only [takeD]
    refine nodup_takeD ?_
    simp only [List.map_cons, List.nodup_cons, ekey, keys_removeD]
    exact ⟨List.Nodup.not_mem_erase h, h.erase k⟩

/-! ## The semantics of the operations of maps on keys of one shape -/

section
variable (hO : O.Sound) {P : Program} {f : Int} {t : Ty}
include hO

theorem set_contains_kind {v : Value} (hv : kindOk t v = true) :
    ∀ {xs : List Value}, (∀ x ∈ xs, kindOk t x = true) →
      O.set_contains P f xs v = .Ok (decide (v ∈ xs))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    have ih := set_contains_kind hv fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [hO.set_contains]
    simp only [value_eq_kind hO (h x List.mem_cons_self) hv, ih]
    by_cases hx : x = v
    · subst hx; simp
    · simp [hx, Ne.symm hx]

theorem map_get_kind {k d : Value} (hk : kindOk t k = true) :
    ∀ {xs : List MapEntry}, KindKeys t xs → O.map_get P f xs k d = .Ok (lookD k d xs)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: xs, h => by
    have hx : kindOk t x = true := h _ List.mem_cons_self
    have ih := map_get_kind hk (d := d) fun e he => h e (List.mem_cons_of_mem _ he)
    rw [hO.map_get]
    simp only [value_eq_kind hO hx hk, ih]
    by_cases hxk : x = k <;> simp [hxk, lookD]

theorem map_remove_kind {k : Value} (hk : kindOk t k = true) :
    ∀ {xs : List MapEntry}, KindKeys t xs → map_remove O P f xs k = .Ok (removeD k xs)
  | [], _ => by simp [map_remove, removeD]
  | .MapEntry x v :: xs, h => by
    have hx : kindOk t x = true := h _ List.mem_cons_self
    have ih := map_remove_kind hk fun e he => h e (List.mem_cons_of_mem _ he)
    rw [map_remove]
    simp only [value_eq_kind hO hx hk, ih]
    by_cases hxk : x = k <;> simp [hxk, removeD]

theorem map_without_kind {ks : List Value} (hks : ∀ x ∈ ks, kindOk t x = true) :
    ∀ {ys : List MapEntry}, KindKeys t ys → map_without O P f ys ks = .Ok (withoutD ks ys)
  | [], _ => by simp [map_without, withoutD]
  | .MapEntry k v :: ys, h => by
    have hk : kindOk t k = true := h _ List.mem_cons_self
    have ih := map_without_kind hks fun e he => h e (List.mem_cons_of_mem _ he)
    rw [map_without]
    simp only [set_contains_kind hO hk hks, ih]
    by_cases hm : k ∈ ks <;> simp [hm, withoutD]

omit hO in
theorem kindKeys_removeD {x : Value} {es : List MapEntry} (h : KindKeys t es) :
    KindKeys t (removeD x es) := fun e he => h e (mem_removeD he)

theorem map_take_kind {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value}, KindKeys t acc → (∀ x ∈ ks, kindOk t x = true) →
      KindKeys t xs → map_take O P f acc ks xs d = .Ok (takeD acc ks xs d)
  | acc, [], _, _, _ => by simp [map_take, takeD]
  | acc, k :: ks, hacc, hks, hxs => by
    have hk := hks k List.mem_cons_self
    rw [map_take, map_get_kind hO hk hxs]
    simp only [map_put, map_remove_kind hO hk hacc, takeD]
    refine map_take_kind ?_ (fun x hx => hks x (List.mem_cons_of_mem _ hx)) hxs
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hk
    · exact kindKeys_removeD hacc e he

theorem distinct_kind : ∀ {xs : List Value}, (∀ x ∈ xs, kindOk t x = true) →
    distinct_values O P f xs = .Ok (decide xs.Nodup)
  | [], _ => by simp [distinct_values]
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, kindOk t y = true := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [distinct_values, contains_function_kind hx, Inox.without_functions_eq fun y hy =>
      contains_function_kind (hxs y hy), set_contains_kind hO hx hxs, distinct_kind hxs]
    by_cases hm : x ∈ xs <;> simp [hm]
end

/-! ## Types of sets and maps of keys, decided by the shape of their values -/

/-- The sets of values of `t`, as Inox types them without type bindings. -/
noncomputable def setOk (t : Ty) : Value → Bool
  | .SetV b xs => decide (erase b = t) && (xs.all (keyOk t) && decide xs.Nodup)
  | _ => false

/-- The maps from values of `k` to values of `w`, as Inox types them without type bindings. -/
noncomputable def mapOk (k w : Ty) : Value → Bool
  | .MapV kt vt es d => (decide (erase kt = k) && decide (erase vt = w)) &&
      (keyOk w d && (es.all (fun e => keyOk k (ekey e) && keyOk w (eval' e)) &&
        decide (es.map ekey).Nodup))
  | _ => false

/-- The types of the parameters of the function of merges: those of `keyTy`, and sets and maps
of these. -/
def dTy : Ty → Bool
  | .SetType k => keyTy k
  | .MapType k w => keyTy k && keyTy w
  | t => keyTy t

/-- The values of a type of `dTy`, as Inox types them without type bindings. -/
noncomputable def tyOk : Ty → Value → Bool
  | .SetType k, v => setOk k v
  | .MapType k w, v => mapOk k w v
  | t, v => keyOk t v

/-- The values of the types of the parameters, position by position. -/
noncomputable def paramsOk : List Value → List Param → Bool
  | [], [] => true
  | v :: vs, .Param _ t :: ps => tyOk t v && paramsOk vs ps
  | _, _ => false

/-- The values of the types, position by position. -/
noncomputable def havesOk : List Value → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => tyOk t v && havesOk vs ts
  | _, _ => false

theorem dTy_erase {t : Ty} (h : dTy t = true) : erase t = t := by
  cases t <;> simp_all [dTy, keyTy, erase, erase_key]

section
variable (hO : O.Sound) {P : Program}
include hO

omit hO in
theorem det_all {t : Ty} (ht : keyTy t = true) {vars : List Binding} :
    ∀ xs : List Value, O.Det (.all_have_type P (.Env [] vars) xs t) (xs.all (keyOk t))
  | [] => Oracle.Det.step fun _ _ => rfl
  | x :: xs => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hqa _ _ (det_key ht x), hqa _ _ (det_all ht xs), List.all_cons]

omit hO in
theorem det_entries {k w : Ty} (hk : keyTy k = true) (hw : keyTy w = true) {vars : List Binding} :
    ∀ es : List MapEntry, O.Det (.map_has_type P (.Env [] vars) es k w)
      (es.all (fun e => keyOk k (ekey e) && keyOk w (eval' e)))
  | [] => Oracle.Det.step fun _ _ => rfl
  | .MapEntry a b :: es => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hqa _ _ (det_key hk a), hqa _ _ (det_key hw b),
      hqa _ _ (det_entries hk hw es), List.all_cons, ekey, eval']

theorem distinct_iff {t : Ty} {xs : List Value} (h : ∀ x ∈ xs, kindOk t x = true) :
    (∃ fuel : Int, distinct_values O P fuel xs = .Ok true) ↔ xs.Nodup := by
  simp [distinct_kind hO h]

theorem det_set {t : Ty} (ht : keyTy t = true) {vars : List Binding} (v : Value) :
    O.Det (.has_type P (.Env [] vars) v (.SetType t)) (setOk t v) :=
  Oracle.Det.step fun qa hqa => by
    cases v <;> simp only [Oracle.rhsWith, setOk]
    rename_i b xs
    rw [hqa _ _ (det_all ht xs)]
    simp only [env_types, Bridge.resolve_empty hO, erase_key ht]
    cases hall : xs.all (keyOk t)
    · simp
    · have hk : ∀ x ∈ xs, kindOk t x = true := fun x hx =>
        keyOk_kind ht (List.all_eq_true.mp hall x hx)
      simp [distinct_iff hO hk]

theorem det_map {k w : Ty} (hk : keyTy k = true) (hw : keyTy w = true) {vars : List Binding}
    (v : Value) : O.Det (.has_type P (.Env [] vars) v (.MapType k w)) (mapOk k w v) :=
  Oracle.Det.step fun qa hqa => by
    cases v <;> simp only [Oracle.rhsWith, mapOk]
    rename_i kt vt es d
    rw [hqa _ _ (det_entries hk hw es), hqa _ _ (det_key hw d)]
    simp only [env_types, Bridge.resolve_empty hO, erase_key hk, erase_key hw]
    cases hall : es.all (fun e => keyOk k (ekey e) && keyOk w (eval' e))
    · simp
    · have hks : ∀ x ∈ es.map ekey, kindOk k x = true := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := List.all_eq_true.mp hall e he
        simp only [Bool.and_eq_true] at this
        exact keyOk_kind hk this.1
      simp [map_keys_eq, distinct_iff hO hks]

theorem det_ty {t : Ty} (ht : dTy t = true) {vars : List Binding} (v : Value) :
    O.Det (.has_type P (.Env [] vars) v t) (tyOk t v) := by
  cases t <;> simp only [dTy, Bool.and_eq_true] at ht
  case SetType k => exact det_set hO ht v
  case MapType k w => exact det_map hO ht.1 ht.2 v
  all_goals exact det_key ht v

theorem det_params : ∀ {ps : List Param}, (∀ p ∈ ps, dTy (paramTy p) = true) →
    ∀ {vars : List Binding} (vs : List Value),
      O.Det (.params_have_types P (.Env [] vars) vs ps) (paramsOk vs ps)
  | [], _, _, [] => Oracle.Det.step fun _ _ => rfl
  | [], _, _, _ :: _ => Oracle.Det.step fun _ _ => rfl
  | .Param _ _ :: _, _, _, [] => Oracle.Det.step fun _ _ => rfl
  | .Param x t :: ps, h, vars, v :: vs => Oracle.Det.step fun qa hqa => by
    have ht : dTy t = true := h _ List.mem_cons_self
    simp only [Oracle.rhsWith, paramsOk, env_bind, hqa _ _ (det_ty hO ht (vars := vars) v),
      hqa _ _ (det_params (fun p hp => h p (List.mem_cons_of_mem _ hp)) vs)]

theorem det_haves : ∀ {ts : List Ty}, (∀ t ∈ ts, dTy t = true) →
    ∀ {vars : List Binding} (vs : List Value),
      O.Det (.have_types P (.Env [] vars) vs ts) (havesOk vs ts)
  | [], _, _, [] => Oracle.Det.step fun _ _ => rfl
  | [], _, _, _ :: _ => Oracle.Det.step fun _ _ => rfl
  | _ :: _, _, _, [] => Oracle.Det.step fun _ _ => rfl
  | t :: ts, h, vars, v :: vs => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, havesOk,
      hqa _ _ (det_ty hO (h _ List.mem_cons_self) (vars := vars) v),
      hqa _ _ (det_haves (fun p hp => h p (List.mem_cons_of_mem _ hp)) (vars := vars) vs)]
end

/-! ## The evaluation of the merge and of its predicate -/

/-- The body of the interpretation: the merge of its parameters. -/
def mergeBody (m a b : Id) : Expr := .MapMerge (.Variable m) (.Variable a) (.Variable b)

/-- The equation of the predicate of the result of the function of merges, at `x`. -/
def mergeEq (x y m a b : Id) : Expr :=
  .Equals (.MapApply (.Variable y) (.Variable x))
    (.IfExpr (.ElementOfSet (.Variable x) (.Variable m)) (.MapApply (.Variable a) (.Variable x))
      (.MapApply (.Variable b) (.Variable x)))

/-- The predicate of the result `y` of the function of merges, of the parameters `m`, `a` and
`b`, with the bound variable `x` of the type `s`. -/
def mergePred (x : Id) (s : Ty) (y m a b : Id) : Expr := .Forall [.Param x s] (mergeEq x y m a b)

/-- The entries of the merge of `ks`, `xs` and `ys`. -/
noncomputable def mergeD (ks : List Value) (xs : List MapEntry) (d1 : Value) (ys : List MapEntry) :
    List MapEntry :=
  takeD (withoutD ks ys) ks xs d1

section
variable (hO : O.Sound) {P : Program}
include hO

/-- The merge of a set and two maps of keys of one shape. -/
theorem eval_mergeBody {qa : Question → Bool} {g : Bool} {fuel : Int} {tys : List TypeBinding}
    {m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) {t : Ty} {base kt1 vt1 kt2 vt2 : Ty}
    {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hks : ∀ k ∈ ks, kindOk t k = true) (hxs : KindKeys t xs) (hys : KindKeys t ys) :
    eval_with O qa P g fuel (.Env tys [.Binding m (.SetV base ks), .Binding a (.MapV kt1 vt1 xs d1),
      .Binding b (.MapV kt2 vt2 ys d2)]) (mergeBody m a b) =
      .Ok (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2) := by
  have hwo : KindKeys t (withoutD ks ys) := fun e he => hys e (mem_withoutD he).1
  simp [mergeBody, eval_with, eval_set_with, env_vars, lookup_var, Ne.symm hma, Ne.symm hmb,
    Ne.symm hab, set_elems, map_without_kind hO hks hys, map_take_kind hO hwo hks hxs, mergeD]

/-- The equation of the predicate holds of the merge, where the values are of one shape. -/
theorem eval_mergeEq {qa : Question → Bool} {g : Bool} {fuel : Int} {tys : List TypeBinding}
    {vars : List Binding} {x y m a b : Id} {t w : Ty} {base kt1 vt1 kt2 vt2 kt vt : Ty}
    {ks : List Value} {xs ys zs : List MapEntry} {d1 d2 d vx : Value}
    (hx : lookup_var vars x = .Ok vx) (hy : lookup_var vars y = .Ok (.MapV kt vt zs d))
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (hvx : kindOk t vx = true) (hks : ∀ k ∈ ks, kindOk t k = true) (hxs : KindKeys t xs)
    (hys : KindKeys t ys) (hzs : KindKeys t zs)
    (hv1 : kindOk w (lookD vx d1 xs) = true) (hv2 : kindOk w (lookD vx d2 ys) = true)
    (he : lookD vx d zs = if vx ∈ ks then lookD vx d1 xs else lookD vx d2 ys) :
    eval_with O qa P g fuel (.Env tys vars) (mergeEq x y m a b) = .Ok (.BoolV true) := by
  have hv : kindOk w (lookD vx d zs) = true := by rw [he]; split <;> assumption
  by_cases hin : vx ∈ ks
  · have e' : lookD vx d zs = lookD vx d1 xs := by simp [he, hin]
    simp [mergeEq, eval_with, eval_set_with, eval_bool_with, env_vars, hx, hy, hm, ha,
      set_elems, map_get_kind hO hvx hzs, map_get_kind hO hvx hxs,
      set_contains_kind hO hvx hks, hin, e', value_eq_kind hO hv1 hv1]
  · have e' : lookD vx d zs = lookD vx d2 ys := by simp [he, hin]
    simp [mergeEq, eval_with, eval_set_with, eval_bool_with, env_vars, hx, hy, hm, hb,
      set_elems, map_get_kind hO hvx hzs, map_get_kind hO hvx hys,
      set_contains_kind hO hvx hks, hin, e', value_eq_kind hO hv2 hv2]
end

theorem takeD_ne_nil {xs : List MapEntry} {d : Value} : ∀ {ks : List Value} {acc : List MapEntry},
    acc ≠ [] → takeD acc ks xs d ≠ []
  | [], _, h => h
  | _ :: _, _, _ => by simp only [takeD]; exact takeD_ne_nil (by simp)

/-- The merge has no entries only where the set and the second map have none. -/
theorem mergeD_nil {ks : List Value} {xs ys : List MapEntry} {d1 : Value}
    (h : mergeD ks xs d1 ys = []) : ks = [] ∧ ys = [] := by
  unfold mergeD at h
  cases ks with
  | cons k ks => simp only [takeD] at h; exact absurd h (takeD_ne_nil (by simp))
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons e ys => obtain ⟨k, v⟩ := e; simp [takeD, withoutD] at h

/-- The equation of the predicate, at a value that isn't comparable with the keys, holds of the merge
of a set and maps without entries, and is stuck at the others. -/
theorem eval_mergeEq_other (hO : O.Sound) {P : Program} {x y m a b : Id} {s t w : Ty}
    {base kt1 vt1 kt2 vt2 kt vt : Ty} {ks : List Value} {xs ys : List MapEntry} {d1 d2 vx : Value}
    (hs : keyTy s = true) (hst : subKey s t = false) (hvx : keyOk s vx = true)
    (hzs : KindKeys t (mergeD ks xs d1 ys)) (hd : kindOk w d2 = true) :
    (∀ qa g fuel tys vars, lookup_var vars x = .Ok vx →
      lookup_var vars y = .Ok (.MapV kt vt (mergeD ks xs d1 ys) d2) →
      lookup_var vars m = .Ok (.SetV base ks) → lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1) →
      lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2) →
      eval_with O qa P g fuel (.Env tys vars) (mergeEq x y m a b) = .Ok (.BoolV true)) ∨
    ∀ qa g fuel tys vars, lookup_var vars x = .Ok vx →
      lookup_var vars y = .Ok (.MapV kt vt (mergeD ks xs d1 ys) d2) →
      eval_with O qa P g fuel (.Env tys vars) (mergeEq x y m a b) = .Stuck := by
  match hz : mergeD ks xs d1 ys with
  | [] =>
    obtain ⟨rfl, rfl⟩ := mergeD_nil hz
    refine .inl fun qa g fuel tys vars hx hy hm ha hb => ?_
    simp [mergeEq, eval_with, eval_set_with, eval_bool_with, env_vars, hx, hy, hm, hb, set_elems,
      hO.map_get, hO.set_contains, value_eq_kind hO hd hd]
  | .MapEntry k v :: rest =>
    have hk : kindOk t k = true := hzs (.MapEntry k v) (by rw [hz]; exact List.mem_cons_self)
    refine .inr fun qa g fuel tys vars hx hy => ?_
    simp [mergeEq, eval_with, env_vars, hx, hy, hO.map_get P fuel (.MapEntry k v :: rest),
      value_eq_other hO hs hst hk hvx]

/-! ## The merge is of the type of the maps -/

theorem lookD_of {Q : Value → Prop} {x d : Value} {es : List MapEntry} (hd : Q d)
    (h : ∀ e ∈ es, Q (eval' e)) : Q (lookD x d es) := by
  rcases lookD_cases x d es with e | ⟨k, he⟩
  · rw [e]; exact hd
  · exact h _ he

/-- The entries of the merge are those of the second map, or have a key of the set and a value
of the first map or its default. -/
theorem mem_mergeD {ks : List Value} {xs ys : List MapEntry} {d1 : Value} {e : MapEntry}
    (h : e ∈ mergeD ks xs d1 ys) :
    e ∈ ys ∨ ∃ k ∈ ks, e = .MapEntry k (lookD k d1 xs) := by
  rcases mem_takeD h with h | h
  · exact .inl (mem_withoutD h).1
  · exact .inr h

theorem nodup_mergeD {ks : List Value} {xs ys : List MapEntry} {d1 : Value}
    (h : (ys.map ekey).Nodup) : ((mergeD ks xs d1 ys).map ekey).Nodup :=
  nodup_takeD (nodup_withoutD h)

theorem setOk_spec {t : Ty} {base : Ty} {ks : List Value} (h : setOk t (.SetV base ks) = true) :
    erase base = t ∧ (∀ k ∈ ks, keyOk t k = true) ∧ ks.Nodup := by
  simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mapOk_spec {k w kt vt : Ty} {es : List MapEntry} {d : Value}
    (h : mapOk k w (.MapV kt vt es d) = true) :
    erase kt = k ∧ erase vt = w ∧ keyOk w d = true ∧
      (∀ e ∈ es, keyOk k (ekey e) = true ∧ keyOk w (eval' e) = true) ∧ (es.map ekey).Nodup := by
  simp only [mapOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩

theorem keyOk_of_tcv {P : Program} {t : Ty} {v : Value} (ht : keyTy t = true) (h : TCV O P t v) :
    keyOk t v = true := by
  cases h with
  | base h =>
    cases t <;> cases v <;>
      simp_all [keyTy, baseV, keyOk, prim_has_type, value_in_range, fp_bits_ok]
  | _ => simp [keyTy] at ht

theorem nodup_of_prims {xs : List Value} (h : prims_distinct xs = true)
    (hp : ∀ x ∈ xs, eq_prim x = true) : xs.Nodup :=
  ((prims_distinct_iff xs).mp h).imp_of_mem fun ha _ h => h (hp _ ha)

/-- A set that closures check at a type of elements that equality compares as values is one of the
type. -/
theorem setOk_of_tcv {P : Program} {K : Ty} {v : Value} (hK : keyTy K = true)
    (hk : ∀ v, kindOk K v = true → eq_prim v = true) (h : TCV O P (.SetType K) v) :
    ∃ base ks, v = .SetV base ks ∧ setOk K (.SetV base ks) = true := by
  cases h with
  | base h => simp [baseV] at h
  | @set _ t xs h hok =>
    have he := fun x hx => keyOk_of_tcv hK (tcve_iff.mp h x hx)
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq, erase_key hK] at hok
    refine ⟨t, xs, rfl, ?_⟩
    simp only [setOk, hok.1, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    exact ⟨he, nodup_of_prims hok.2 fun x hx => hk x (keyOk_kind hK (he x hx))⟩

/-- `setOk_of_tcv` for maps. -/
theorem mapOk_of_tcv {P : Program} {K V : Ty} {v : Value} (hK : keyTy K = true) (hV : keyTy V = true)
    (hk : ∀ v, kindOk K v = true → eq_prim v = true) (h : TCV O P (.MapType K V) v) :
    ∃ kt vt es d, v = .MapV kt vt es d ∧ mapOk K V (.MapV kt vt es d) = true := by
  cases h with
  | base h => simp [baseV] at h
  | @map _ _ k t xs d h hd hok =>
    have he : ∀ e ∈ xs, keyOk K (ekey e) = true ∧ keyOk V (eval' e) = true := fun ⟨a, b⟩ hm =>
      (tcvm_iff.mp h a b hm).imp (keyOk_of_tcv hK) (keyOk_of_tcv hV)
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq, erase_key hK, erase_key hV] at hok
    refine ⟨k, t, xs, d, rfl, ?_⟩
    simp only [mapOk, hok.1.1, hok.2, keyOk_of_tcv hV hd, decide_true, Bool.true_and,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨he, ?_⟩
    rw [← map_keys_eq]
    refine nodup_of_prims hok.1.2 fun x hx => ?_
    rw [map_keys_eq] at hx
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hx
    exact hk _ (keyOk_kind hK (he e hm).1)

/-- The merge of a set and maps of the types is a map of the types. -/
theorem mapOk_merge {k w base kt1 vt1 kt2 vt2 : Ty} {ks : List Value} {xs ys : List MapEntry}
    {d1 d2 : Value} (hs : setOk k (.SetV base ks) = true) (h1 : mapOk k w (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOk k w (.MapV kt2 vt2 ys d2) = true) :
    mapOk k w (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2) = true := by
  obtain ⟨-, hks, -⟩ := setOk_spec hs
  obtain ⟨-, -, hd1, hxs, -⟩ := mapOk_spec h1
  obtain ⟨hk2, hv2, hd2, hys, hn⟩ := mapOk_spec h2
  simp only [mapOk, hk2, hv2, hd2, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  refine ⟨fun e he => ?_, nodup_mergeD hn⟩
  rcases mem_mergeD he with he | ⟨x, hx, rfl⟩
  · exact hys e he
  · exact ⟨hks x hx, lookD_of (Q := fun v => keyOk w v = true) hd1 fun e he => (hxs e he).2⟩

/-- The merge of a set and maps of the types, as `OfTy` types them, is a map of the types. -/
theorem ofTy_merge {cs : List Constructor} {ss : List ADTSort} {k w base kt1 vt1 kt2 vt2 : Ty}
    (hk : keyTy k = true) {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hs : OfTy cs ss (.SetType k) (.SetV base ks)) (h1 : OfTy cs ss (.MapType k w) (.MapV kt1 vt1 xs d1))
    (h2 : OfTy cs ss (.MapType k w) (.MapV kt2 vt2 ys d2)) :
    OfTy cs ss (.MapType k w) (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2) := by
  cases hs with | set hks _ _ =>
  cases h1 with | map _ hw1 hd1 _ _ _ =>
  cases h2 with | map hk2 hw2 hd2 hek hew hn =>
  have hmem : ∀ k' w', MapEntry.MapEntry k' w' ∈ mergeD ks xs d1 ys →
      OfTy cs ss k k' ∧ OfTy cs ss w w' := by
    intro k' w' he
    rcases mem_mergeD he with he | ⟨x, hx, he⟩
    · exact ⟨hk2 _ _ he, hw2 _ _ he⟩
    · cases he
      refine ⟨hks _ hx, lookD_of hd1 fun e he => ?_⟩
      obtain ⟨a, b⟩ := e
      exact hw1 a b he
  refine .map (fun k' w' he => (hmem k' w' he).1) (fun k' w' he => (hmem k' w' he).2) hd2 hek hew ?_
  intro hp
  rw [map_keys_eq]
  match hz : mergeD ks xs d1 ys with
  | [] => simp
  | e0 :: rest =>
    have he0 : e0 ∈ mergeD ks xs d1 ys := hz ▸ List.mem_cons_self
    obtain ⟨a0, b0⟩ := e0
    have hp0 : eqPrim a0 = true := hp a0 (by rw [hz]; simp [map_keys])
    have hka0 : kindOk k a0 = true := ofTy_kind hk (hmem a0 b0 he0).1
    have hys : (map_keys ys).Nodup := hn fun x hx => by
      rw [map_keys_eq] at hx
      obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp hx
      show eqPrim a = true
      rw [eqPrim_kind (ofTy_kind hk (hk2 a b he)) hka0]
      exact hp0
    rw [← hz]
    rw [map_keys_eq] at hys
    exact nodup_mergeD hys

/-! ## The predicate holds of the merge -/

theorem tyOk_key {t : Ty} (ht : keyTy t = true) (v : Value) : tyOk t v = keyOk t v := by
  cases t <;> simp_all [keyTy, tyOk]

theorem dTy_key {t : Ty} (ht : keyTy t = true) : dTy t = true := by
  cases t <;> simp_all [keyTy, dTy]

theorem occurs_free_type_key {z : Id} {t : Ty} (ht : keyTy t = true) :
    occurs_free_type z t = false := by
  cases t <;> simp_all [keyTy, occurs_free_type]

theorem occurs_free_mergePred {x z y m a b : Id} {s : Ty} (hs : keyTy s = true) (hzx : z ≠ x)
    (hz : z = y ∨ z = m ∨ z = a ∨ z = b) : occurs_free z (mergePred x s y m a b) = true := by
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp [mergePred, mergeEq, occurs_free, occurs_free_params, occurs_free_type_key hs, mem_id,
      param_ids, hzx]

section
variable (hO : O.Sound) {P : Program}
include hO

/-- The predicate holds of the merge of values of the types, at each value of the type of its
bound variable. -/
theorem det_prop_holds {K V s : Ty} (hK : keyTy K = true) (hV : keyTy V = true)
    (hs : BinderOk P s K) {x y m a b : Id} (hxy : x ≠ y) (hxm : x ≠ m) (hxa : x ≠ a)
    (hxb : x ≠ b) {vars : List Binding} {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value}
    {xs ys : List MapEntry} {d1 d2 : Value}
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (hy : lookup_var vars y = .Ok (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2))
    (h0 : setOk K (.SetV base ks) = true) (h1 : mapOk K V (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOk K V (.MapV kt2 vt2 ys d2) = true) :
    O.Det (.prop_holds P (capture (.Env [] vars) (mergePred x s y m a b)) (mergePred x s y m a b))
      true := by
  have hsK := hs.1
  obtain ⟨-, hks, -⟩ := setOk_spec h0
  obtain ⟨-, -, hd1, hxs, -⟩ := mapOk_spec h1
  obtain ⟨-, -, hd2, hys, -⟩ := mapOk_spec h2
  have hks' : ∀ k ∈ ks, kindOk K k = true := fun k hk => keyOk_kind hK (hks k hk)
  have hxs' : KindKeys K xs := fun e he => keyOk_kind hK (hxs e he).1
  have hys' : KindKeys K ys := fun e he => keyOk_kind hK (hys e he).1
  have hzs' : KindKeys K (mergeD ks xs d1 ys) := fun e he => by
    rcases mem_mergeD he with he | ⟨k, hk, rfl⟩
    · exact hys' e he
    · exact hks' k hk
  -- the variables of the predicate have their values in what it captures
  have hlk : ∀ z, z ≠ x → (z = y ∨ z = m ∨ z = a ∨ z = b) → ∀ w : Value,
      lookup_var (.Binding x w :: env_vars (capture (capture (.Env [] vars)
        (mergePred x s y m a b)) (mergePred x s y m a b))) z = lookup_var vars z := by
    intro z hzx hz w
    have hf := occurs_free_mergePred hsK hzx hz (y := y) (m := m) (a := a) (b := b)
    simp only [lookup_var, hzx, dite_false, capture, env_vars, Canon.lookup_sort_trim hf]
  apply Oracle.Det.step; intro qa hqa
  simp only [Oracle.rhsWith]
  refine decide_eq_true fun vs fuel r => ?_
  have hpw := hqa _ _ (det_params hO (P := P) (ps := [.Param x s])
    (by simpa [paramTy] using dTy_key hsK)
    (vars := env_vars (capture (.Env [] (env_vars (capture (.Env [] vars) (mergePred x s y m a b))))
      (.Forall [.Param x s] (.BooleanLiteral true)))) vs)
  simp only [mergePred, capture, env_vars] at hpw hlk ⊢
  rw [hpw]
  cases hp : paramsOk vs [.Param x s]
  · simp
  obtain ⟨vx, rfl, hvx⟩ : ∃ vx, vs = [vx] ∧ keyOk s vx = true := by
    match vs, hp with
    | [vx], hp => exact ⟨vx, rfl, by simpa [paramsOk, tyOk_key hsK] using hp⟩
    | [], hp => simp [paramsOk] at hp
    | _ :: _ :: _, hp => simp [paramsOk] at hp
  simp only [param_ids, bind_all, append_env, Bool.not_true, Bool.false_or]
  have hd2' := keyOk_kind hV hd2
  have hev : (∀ qa n, eval_with O qa P true n (.Env [] (.Binding x vx :: sort_bindings
      (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) []
        (sort_bindings (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) [] vars)))))
      (mergeEq x y m a b) = .Ok (.BoolV true)) ∨ partialFns P = true ∧
      ∀ qa n, eval_with O qa P true n (.Env [] (.Binding x vx :: sort_bindings
      (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) []
        (sort_bindings (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) [] vars)))))
      (mergeEq x y m a b) = .Stuck := by
    have lx := fun w => (hlk y hxy.symm (by simp) w).trans hy
    have lm := fun w => (hlk m hxm.symm (by simp) w).trans hm
    have la := fun w => (hlk a hxa.symm (by simp) w).trans ha
    have lb := fun w => (hlk b hxb.symm (by simp) w).trans hb
    cases hsk : subKey s K with
    | true =>
      exact .inl fun qa n => eval_mergeEq hO (by simp [lookup_var]) (lx vx) (lm vx) (la vx) (lb vx)
        (subKey_keyOk hsk hvx) hks' hxs' hys' hzs'
        (keyOk_kind hV (lookD_of (Q := fun v => keyOk V v = true) hd1 fun e he => (hxs e he).2))
        (keyOk_kind hV (lookD_of (Q := fun v => keyOk V v = true) hd2 fun e he => (hys e he).2))
        (lookD_merge vx d1 d2 ks xs ys)
    | false =>
      have hP := hs.2.resolve_left (by simp [hsk])
      rcases eval_mergeEq_other hO (P := P) hsK hsk hvx hzs' hd2' with h | h
      · exact .inl fun qa n => h _ _ _ _ _ (by simp [lookup_var]) (lx vx) (lm vx) (la vx) (lb vx)
      · exact .inr ⟨hP, fun qa n => h _ _ _ _ _ (by simp [lookup_var]) (lx vx)⟩
  rcases hev with hev | ⟨hP, hev⟩
  · simp only [hev qa fuel]
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · by_cases hr : r = .BoolV true
      · subst hr; simp [value_holds_with]
      · simp [Ne.symm hr]
    · split
      · exact decide_eq_true ⟨0, by simp [hev]⟩
      · exact hqa _ _ (Oracle.Det.step fun qa' _ => by
          simp only [Oracle.rhsWith]
          exact decide_eq_true ⟨0, .BoolV true, by simp [hev, value_holds_with]⟩)
  · simp only [hev qa fuel]
    split
    · simp only [reduceCtorEq, decide_false, Bool.not_false, Bool.true_or, Bool.true_and]
      exact decide_eq_true ⟨0, by simp [hev]⟩
    · simp [partialFns] at hP

/-- The predicate holds of the merge of values of the types. -/
theorem det_holds {K V s : Ty} (hK : keyTy K = true) (hV : keyTy V = true)
    (hs : BinderOk P s K) {x y m a b : Id} (hxy : x ≠ y) (hxm : x ≠ m) (hxa : x ≠ a)
    (hxb : x ≠ b) {vars : List Binding} {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value}
    {xs ys : List MapEntry} {d1 d2 : Value}
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (hy : lookup_var vars y = .Ok (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2))
    (h0 : setOk K (.SetV base ks) = true) (h1 : mapOk K V (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOk K V (.MapV kt2 vt2 ys d2) = true) :
    O.Det (.holds P (.Env [] vars) (mergePred x s y m a b)) true :=
  Oracle.Det.step fun qa hqa => by
    have hp := hqa _ _ (det_prop_holds hO (P := P) hK hV hs hxy hxm hxa hxb hm ha hb hy h0 h1 h2)
    simp only [Oracle.rhsWith]
    refine decide_eq_true ⟨0, .PropV (mergePred x s y m a b) (capture (.Env [] vars)
      (mergePred x s y m a b)), ?_⟩
    simp only [mergePred] at hp ⊢
    simp [eval_with, value_holds_with, hp]

/-- The merge of values of the types is of the refined type of the result. -/
theorem det_refined {K V s : Ty} (hK : keyTy K = true) (hV : keyTy V = true)
    (hs : BinderOk P s K) {x y m a b : Id} (hxy : x ≠ y) (hxm : x ≠ m) (hxa : x ≠ a)
    (hxb : x ≠ b) (hym : y ≠ m) (hya : y ≠ a) (hyb : y ≠ b) {vars : List Binding}
    {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (h0 : setOk K (.SetV base ks) = true) (h1 : mapOk K V (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOk K V (.MapV kt2 vt2 ys d2) = true) :
    O.Det (.has_type P (.Env [] vars) (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2)
      (.RefinementType y (.MapType K V) (mergePred x s y m a b))) true :=
  Oracle.Det.step fun qa hqa => by
    have e1 := hqa _ _ (det_map hO (P := P) hK hV (vars := vars) (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2))
    have e2 := hqa _ _ (det_holds hO (P := P) hK hV hs hxy hxm hxa hxb (vars := .Binding y
      (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2) :: vars)
      (by simpa [lookup_var, Ne.symm hym] using hm) (by simpa [lookup_var, Ne.symm hya] using ha)
      (by simpa [lookup_var, Ne.symm hyb] using hb) (by simp [lookup_var]) h0 h1 h2)
    simp only [Oracle.rhsWith, env_bind, e1, e2, mapOk_merge h0 h1 h2, Bool.and_self]

end

/-! ## The interpretation is a function value of its type -/

/-- The type of the function of merges, of the parameters `m`, `a` and `b`, of the result `y`, and
whose predicate binds `x` of the type `s`. -/
def mergeTy (K V s : Ty) (x y m a b : Id) : Ty :=
  .PiType [.Param m (.SetType K), .Param a (.MapType K V), .Param b (.MapType K V)]
    (.RefinementType y (.MapType K V) (mergePred x s y m a b))

/-- The parameters of the interpretation, `m`, `a` and `b`, of the types of those of the function. -/
def mergeParams (K V : Ty) (m a b : Id) : List Param :=
  [.Param m (.SetType K), .Param a (.MapType K V), .Param b (.MapType K V)]

theorem mergeTy_eq (K V s : Ty) (x y m a b : Id) : mergeTy K V s x y m a b =
    .PiType (mergeParams K V m a b) (.RefinementType y (.MapType K V) (mergePred x s y m a b)) := rfl

theorem interpClosure_merge (K V s : Ty) (x y m0 a0 b0 m a b : Id) :
    interpClosure (mergeTy K V s x y m0 a0 b0) [m, a, b] (mergeBody m a b) =
      .ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []) := by
  simp [interpClosure, mergeTy, interpParams, param_types, mergeParams]

theorem subst_type_key {t : Ty} (ht : keyTy t = true) : subst_type [] t = t := by
  cases t <;> simp_all [keyTy, subst_type, ctx_type]

/-- The type of functions of merges, without refinements. -/
def mergeFnTy (K V : Ty) : Ty :=
  .FunctionType [.SetType K, .MapType K V, .MapType K V] (.MapType K V)

theorem erase_mergeTy {K V s : Ty} (hK : keyTy K = true) (hV : keyTy V = true) {x y m a b : Id} :
    erase (mergeTy K V s x y m a b) = mergeFnTy K V := by
  simp [mergeTy, mergeFnTy, erase, erase_params, erase_key hK, erase_key hV]

/-- The oracle admits the merges of maps in `P`, at their type. -/
def MergeAdm (O : Oracle) (P : Program) (K V : Ty) : Prop :=
  ∀ m a b : Id, m ≠ a → m ≠ b → a ≠ b → O.admits P (mergeFnTy K V)
    (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) = true

/-- The interpretation type checks at the type of the function, whatever the lambdas `L`. -/
theorem admissible_merge {K V s : Ty} (hK : keyTy K = true) (hV : keyTy V = true) {x y m0 a0 b0 : Id}
    {m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (P : Program) (L : List LambdaEntry) :
    admissible O P L (mergeTy K V s x y m0 a0 b0)
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) = true := by
  simp only [admissible]
  refine decide_eq_true ⟨.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []), [], ?_⟩
  rw [Inox.Equivalent.eqv_refl]
  cases P
  simp [instances_ok, value_checks, mergeTy, erase, erase_params, erase_key hK, erase_key hV,
    env_subst, subst_types, param_types, mergeParams, subst_type, subst_type_key hK,
    subst_type_key hV, type_of, mergeBody, zip_params, erase_all, append_params,
    ctx_type, erase_type, param_ids, Ne.symm hma, Ne.symm hmb, Ne.symm hab, pure_expr, reads_declared,
    declared_type, declared_key hK, declared_key hV, captured_typed, no_type_bindings, fo_type_key hK]
  exact .inl ⟨⟨[], by simp [ctx_bound, ctx_covers, declared_params]⟩, by simp [is_type]⟩

theorem setOk_shape {t : Ty} {v : Value} (h : setOk t v = true) : ∃ base ks, v = .SetV base ks := by
  cases v <;> simp [setOk] at h
  exact ⟨_, _, rfl⟩

theorem mapOk_shape {k w : Ty} {v : Value} (h : mapOk k w v = true) :
    ∃ kt vt es d, v = .MapV kt vt es d := by
  cases v <;> simp [mapOk] at h
  exact ⟨_, _, _, _, rfl⟩

/-- Arguments of the types of the parameters: a set and two maps of the types. -/
theorem paramsOk_merge {K V : Ty} {m a b : Id} {vs : List Value}
    (h : paramsOk vs (mergeParams K V m a b) = true) :
    ∃ base ks kt1 vt1 xs d1 kt2 vt2 ys d2,
      vs = [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2] ∧
      setOk K (.SetV base ks) = true ∧ mapOk K V (.MapV kt1 vt1 xs d1) = true ∧
      mapOk K V (.MapV kt2 vt2 ys d2) = true := by
  match vs, h with
  | [v1, v2, v3], h =>
    simp only [paramsOk, mergeParams, tyOk, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨base, ks, e1⟩ := setOk_shape h1
    obtain ⟨kt1, vt1, xs, d1, e2⟩ := mapOk_shape h2
    obtain ⟨kt2, vt2, ys, d2, e3⟩ := mapOk_shape h3
    subst e1 e2 e3
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h =>
    simp [paramsOk, mergeParams] at h

theorem havesOk_merge {K V : Ty} {m a b : Id} (vs : List Value) :
    havesOk vs [.SetType K, .MapType K V, .MapType K V] = paramsOk vs (mergeParams K V m a b) := by
  match vs with
  | [_, _, _] => simp [havesOk, paramsOk, mergeParams]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [havesOk, paramsOk, mergeParams]

theorem kinds_of_ok {K V : Ty} (hK : keyTy K = true) {base kt vt : Ty} {ks : List Value}
    {es : List MapEntry} {d : Value} (hs : setOk K (.SetV base ks) = true)
    (hm : mapOk K V (.MapV kt vt es d) = true) :
    (∀ k ∈ ks, kindOk K k = true) ∧ KindKeys K es :=
  ⟨fun k hk => keyOk_kind hK ((setOk_spec hs).2.1 k hk),
    fun e he => keyOk_kind hK ((mapOk_spec hm).2.2.2.1 e he).1⟩

/-! ## The interpretation is congruent -/

/-- The entries have keys of the shape of `K` and values of the shape of `V`. -/
def KindEntries (K V : Ty) (es : List MapEntry) : Prop :=
  ∀ e ∈ es, kindOk K (ekey e) = true ∧ kindOk V (eval' e) = true

theorem lookD_irrel {x d d' : Value} : ∀ {es : List MapEntry}, x ∈ es.map ekey →
    lookD x d es = lookD x d' es
  | [], h => by simp at h
  | .MapEntry k v :: rest, h => by
    simp only [lookD]
    split
    · rfl
    · next hk =>
      simp only [List.map_cons, ekey, List.mem_cons] at h
      exact lookD_irrel (h.resolve_left (Ne.symm hk))

theorem lookD_not_mem {x d : Value} : ∀ {es : List MapEntry}, x ∉ es.map ekey → lookD x d es = d
  | [], _ => rfl
  | .MapEntry k v :: rest, h => by
    simp only [List.map_cons, ekey, List.mem_cons, not_or] at h
    simp only [lookD, Ne.symm h.1, ite_false]
    exact lookD_not_mem h.2

theorem lookD_kind {V : Ty} {x d : Value} {es : List MapEntry} {K : Ty} (hd : kindOk V d = true)
    (h : KindEntries K V es) : kindOk V (lookD x d es) = true :=
  lookD_of (Q := fun v => kindOk V v = true) hd fun e he => (h e he).2

section
variable (hO : O.Sound) {P : Program} {qa : Question → Bool} {n : Int}
include hO

/-- Values of one shape are the same up to any positive depth where they are equal. -/
theorem same_kind (hn : 0 < n) {t : Ty} {a b : Value} (ha : kindOk t a = true)
    (hb : kindOk t b = true) : same_upto_with O qa P n a b = decide (a = b) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ n ≤ 0 by omega, ↓reduceDIte]
  have e := fun f => value_eq_kind hO (P := P) (f := f) ha hb
  cases t <;> cases a <;> simp only [kindOk, Bool.false_eq_true] at ha <;> simp [e]

theorem same_member_kind (hn : 0 < n) {t : Ty} {v : Value} (hv : kindOk t v = true) :
    ∀ {xs : List Value}, (∀ x ∈ xs, kindOk t x = true) →
      same_member_with O qa P n xs v = decide (v ∈ xs)
  | [], _ => by simp [same_member_with]
  | x :: xs, h => by
    rw [same_member_with, same_kind hO hn hv (h x List.mem_cons_self),
      same_member_kind hn hv fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

theorem same_subset_kind (hn : 0 < n) {t : Ty} {ys : List Value} (hys : ∀ y ∈ ys, kindOk t y = true) :
    ∀ {xs : List Value}, (∀ x ∈ xs, kindOk t x = true) →
      same_subset_with O qa P n xs ys = decide (∀ x ∈ xs, x ∈ ys)
  | [], _ => by simp [same_subset_with]
  | x :: xs, h => by
    rw [same_subset_with, same_member_kind hO hn (h x List.mem_cons_self) hys,
      same_subset_kind hn hys fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

/-- Sets of values of one shape are the same up to any positive depth where they have the same
elements. -/
theorem same_set_kind (hn : 0 < n) {t base base' : Ty} {xs ys : List Value}
    (hxs : ∀ x ∈ xs, kindOk t x = true) (hys : ∀ y ∈ ys, kindOk t y = true) :
    same_upto_with O qa P n (.SetV base xs) (.SetV base' ys) = true ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ n ≤ 0 by omega, ↓reduceDIte]
  simp only [same_subset_kind hO hn hys hxs, same_subset_kind hO hn hxs hys, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

theorem same_key_kind (hn : 0 < n) {K : Ty} {k : Value} (hk : kindOk K k = true) :
    ∀ {seen : List MapEntry}, KindKeys K seen →
      same_key_with O qa P n seen k = decide (k ∈ seen.map ekey)
  | [], _ => by simp [same_key_with]
  | .MapEntry k2 v2 :: rest, h => by
    have h2 : kindOk K k2 = true := h _ List.mem_cons_self
    rw [same_key_with, same_kind hO hn hk h2,
      same_key_kind hn hk fun e he => h e (List.mem_cons_of_mem _ he)]
    simp [ekey]

theorem same_entry_kind (hn : 0 < n) {K V : Ty} {k v e : Value} (hk : kindOk K k = true)
    (hv : kindOk V v = true) (he : kindOk V e = true) :
    ∀ {ys : List MapEntry}, KindEntries K V ys →
      same_entry_with O qa P n ys e k v = decide (v = lookD k e ys)
  | [], _ => by rw [same_entry_with, same_kind hO hn hv he]; rfl
  | .MapEntry k2 v2 :: rest, h => by
    have h2 := h _ List.mem_cons_self
    simp only [ekey, eval'] at h2
    rw [same_entry_with]
    simp only [same_kind hO hn hk h2.1, same_kind hO hn hv h2.2,
      same_entry_kind hn hk hv he fun e he => h e (List.mem_cons_of_mem _ he), lookD,
      decide_eq_true_eq]
    by_cases hkk : k = k2
    · subst hkk; simp
    · simp [hkk, Ne.symm hkk]

theorem same_entries_kind (hn : 0 < n) {K V : Ty} {ys : List MapEntry} {e : Value}
    (hys : KindEntries K V ys) (he : kindOk V e = true) :
    ∀ {seen xs : List MapEntry}, KindKeys K seen → KindEntries K V xs →
      (same_entries_of_with O qa P n seen xs ys e = true ↔
        ∀ k ∈ xs.map ekey, k ∉ seen.map ekey → lookD k e xs = lookD k e ys)
  | seen, [], _, _ => by simp [same_entries_of_with]
  | seen, .MapEntry k v :: rest, hs, hx => by
    have h0 := hx _ List.mem_cons_self
    have hr : KindEntries K V rest := fun e he => hx e (List.mem_cons_of_mem _ he)
    have hs' : KindKeys K (.MapEntry k v :: seen) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact h0.1
      · exact hs e he
    simp only [ekey, eval'] at h0
    rw [same_entries_of_with, Bool.and_eq_true, same_entries_kind hn hys he hs' hr,
      same_key_kind hO hn h0.1 hs, same_entry_kind hO hn h0.1 h0.2 he hys]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.map_cons, ekey, List.mem_cons, not_or,
      lookD]
    constructor
    · rintro ⟨h1, h2⟩ k' hk' hns
      by_cases hkk : k = k'
      · subst hkk; simp only [ite_true]; exact h1.resolve_left hns
      · simp only [hkk, ite_false]
        exact h2 k' (hk'.resolve_left (Ne.symm hkk)) ⟨Ne.symm hkk, hns⟩
    · intro h
      refine ⟨?_, fun k' hk' hns => ?_⟩
      · by_cases hks : k ∈ seen.map ekey
        · exact .inl hks
        · exact .inr (by simpa using h k (.inl rfl) hks)
      · have := h k' (.inr hk') hns.2
        simpa [Ne.symm hns.1] using this

/-- Maps of keys and values of one shape are the same up to any positive depth where they have the
same default and the same value at each key. -/
theorem same_map_kind (hn : 0 < n) {K V kt vt kt' vt' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hxs : KindEntries K V xs) (hys : KindEntries K V ys) (hd : kindOk V d = true)
    (he : kindOk V e = true) :
    same_upto_with O qa P n (.MapV kt vt xs d) (.MapV kt' vt' ys e) = true ↔
      d = e ∧ ∀ k, lookD k d xs = lookD k e ys := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ n ≤ 0 by omega, ↓reduceDIte]
  have nil : KindKeys K [] := by simp [KindKeys]
  simp only [Bool.and_eq_true, same_kind hO hn hd he, decide_eq_true_eq,
    same_entries_kind hO hn hys he nil hxs, same_entries_kind hO hn hxs hd nil hys]
  simp only [List.map_nil, List.not_mem_nil, not_false_eq_true, forall_const]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨rfl, fun k => ?_⟩
    by_cases hk : k ∈ xs.map ekey
    · exact h1 k hk
    · by_cases hk' : k ∈ ys.map ekey
      · exact (h2 k hk').symm
      · rw [lookD_not_mem hk, lookD_not_mem hk']
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, fun k _ => h k, fun k _ => (h k).symm⟩

omit hO in
theorem kindEntries_of_mapOk {K V kt vt : Ty} (hK : keyTy K = true) (hV : keyTy V = true)
    {es : List MapEntry} {d : Value} (h : mapOk K V (.MapV kt vt es d) = true) :
    KindEntries K V es ∧ kindOk V d = true := by
  obtain ⟨-, -, hd, hes, -⟩ := mapOk_spec h
  exact ⟨fun e he => ⟨keyOk_kind hK (hes e he).1, keyOk_kind hV (hes e he).2⟩, keyOk_kind hV hd⟩

end

section
variable (hO : O.Sound) {P : Program}
include hO

/-- The application of the interpretation to a set and two maps of keys of one shape. -/
theorem apply_merge {qa : Question → Bool} {fuel : Int} {K V : Ty} {m a b : Id} (hma : m ≠ a)
    (hmb : m ≠ b) (hab : a ≠ b) {t : Ty} {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value}
    {xs ys : List MapEntry} {d1 d2 : Value}
    (hks : ∀ k ∈ ks, kindOk t k = true) (hxs : KindKeys t xs) (hys : KindKeys t ys) :
    apply_with O qa P true fuel (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
      [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2] =
      if fuel ≤ 0 then .OutOfFuel else .Ok (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2) := by
  rw [apply_with]
  split
  · simp
  · simp only [mergeParams, param_ids, bind_all, append_env]
    exact eval_mergeBody hO hma hmb hab hks hxs hys


theorem erase_mergeParams {K V : Ty} (hK : keyTy K = true) (hV : keyTy V = true) (m a b : Id) :
    erase_params (O.resolve_params [] (mergeParams K V m a b)) =
      [.SetType K, .MapType K V, .MapType K V] := by
  simp [mergeParams, hO.resolve_params, Bridge.resolve_empty hO, erase_params, erase, erase_key hK,
    erase_key hV]

theorem erase_mergeParams_all {K V : Ty} (hK : keyTy K = true) (hV : keyTy V = true) (m a b : Id) :
    erase_all (O.resolve_all [] (param_types (mergeParams K V m a b))) =
      [.SetType K, .MapType K V, .MapType K V] := by
  simp [mergeParams, param_types, hO.resolve_all, Bridge.resolve_empty hO, erase_all, erase,
    erase_key hK, erase_key hV]

/-- The applications of the interpretation to arguments of the types of the parameters have
values of the type of the result. -/
theorem det_pi_merge {K V s : Ty} (hK : keyTy K = true) (hV : keyTy V = true)
    (hs : BinderOk P s K) {x y m0 a0 b0 m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b)
    (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0) (hxb : x ≠ b0) (hym : y ≠ m0) (hya : y ≠ a0)
    (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0) (hab0 : a0 ≠ b0) :
    O.Det (.pi_has_type P (.Env [] []) (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
      (mergeParams K V m0 a0 b0) (.RefinementType y (.MapType K V) (mergePred x s y m0 a0 b0)))
      true :=
  Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith]
    refine decide_eq_true fun vs fuel r bs => ?_
    have hd : ∀ t ∈ [Ty.SetType K, .MapType K V, .MapType K V], dTy t = true := by
      simp [dTy, hK, hV]
    have hdp : ∀ p ∈ mergeParams K V m0 a0 b0, dTy (paramTy p) = true := by
      simp [mergeParams, paramTy, dTy, hK, hV]
    have e1 := hqa _ _ (det_haves hO (P := P) hd (vars := []) vs)
    have e2 := hqa _ _ (det_params hO (P := P) hdp (vars := []) vs)
    simp only [env_vars, env_types, erase_mergeParams hO hK hV, Bridge.resolve_empty hO, erase,
      erase_key hK, erase_key hV, e1, e2, havesOk_merge (m := m0) (a := a0) (b := b0)]
    cases hp : paramsOk vs (mergeParams K V m0 a0 b0)
    · simp
    obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := paramsOk_merge hp
    obtain ⟨hks, hxs⟩ := kinds_of_ok hK h0 h1
    obtain ⟨-, hys⟩ := kinds_of_ok hK h0 h2
    rw [apply_merge hO hma hmb hab hks hxs hys]
    by_cases hf : fuel ≤ 0
    · simp [hf]
    by_cases hr : r = .MapV kt2 vt2 (mergeD ks xs d1 ys) d2
    · subst hr
      by_cases hbs : bs = [.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
          .Binding b0 (.MapV kt2 vt2 ys d2)]
      · subst hbs
        have e3 := hqa _ _ (det_map hO (P := P) hK hV (vars := [])
          (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2))
        have e4 := hqa _ _ (det_refined hO (P := P) hK hV hs hxy hxm hxa hxb hym hya hyb
          (vars := [.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
            .Binding b0 (.MapV kt2 vt2 ys d2)])
          (by simp [lookup_var]) (by simp [lookup_var, Ne.symm hma0])
          (by simp [lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)
        simp [append_env, e3, e4, mapOk_merge h0 h1 h2]
      · have : bind_all (param_ids (mergeParams K V m0 a0 b0))
            [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2] ≠ .Ok bs := by
          simp [mergeParams, param_ids, bind_all]
          exact fun h => hbs h.symm
        simp [this]
    · simp [hf, Ne.symm hr]


/-- The applications of the interpretation to arguments of the types of the parameters have
values. -/
theorem det_terminates_merge {K V : Ty} (hK : keyTy K = true) (hV : keyTy V = true)
    {m0 a0 b0 m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) :
    O.Det (.pi_terminates P (.Env [] []) (.ClosureV (mergeParams K V m a b) (mergeBody m a b)
      (.Env [] [])) (mergeParams K V m0 a0 b0)) true :=
  Oracle.Det.step fun qa hqa => by
    have hdp : ∀ p ∈ mergeParams K V m0 a0 b0, dTy (paramTy p) = true := by
      simp [mergeParams, paramTy, dTy, hK, hV]
    have e := fun vs => hqa _ _ (det_params hO (P := P) hdp (vars := []) vs)
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    cases ft
    · rfl
    simp only [Oracle.rhsWith]
    refine decide_eq_true fun vs => ?_
    rw [e vs]
    cases hp : paramsOk vs (mergeParams K V m0 a0 b0)
    · simp
    obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := paramsOk_merge hp
    obtain ⟨hks, hxs⟩ := kinds_of_ok hK h0 h1
    obtain ⟨-, hys⟩ := kinds_of_ok hK h0 h2
    simp only [Bool.not_true, Bool.false_or]
    exact decide_eq_true ⟨1, .MapV kt2 vt2 (mergeD ks xs d1 ys) d2,
      by simp [apply_merge hO (fuel := 1) hma hmb hab hks hxs hys]⟩

/-- The interpretation is congruent: applied to arguments of the types of its parameters that are
the same at every depth, its results are the same at every depth. -/
theorem det_congruent_merge {K V : Ty} (hK : keyTy K = true) (hV : keyTy V = true) {m a b : Id}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) :
    O.Det (.congruent P (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))) true :=
  Oracle.Det.step fun qa hqa => by
    have hdt : ∀ t ∈ [Ty.SetType K, .MapType K V, .MapType K V], dTy t = true := by
      simp [dTy, hK, hV]
    simp only [Oracle.rhsWith, env_types, erase_mergeParams_all hO hK hV]
    refine decide_eq_true fun vs ws => ?_
    rw [hqa _ _ (det_haves hO (P := P) hdt (vars := []) vs),
      hqa _ _ (det_haves hO (P := P) hdt (vars := []) ws), havesOk_merge (m := m) (a := a) (b := b),
      havesOk_merge (m := m) (a := a) (b := b)]
    cases hp : paramsOk vs (mergeParams K V m a b)
    · simp
    cases hq : paramsOk ws (mergeParams K V m a b)
    · simp
    obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := paramsOk_merge hp
    obtain ⟨base', ks', kt1', vt1', xs', d1', kt2', vt2', ys', d2', rfl, h0', h1', h2'⟩ :=
      paramsOk_merge hq
    by_cases hl : ∀ n, all_same_upto_with O qa P n
        [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2]
        [.SetV base' ks', .MapV kt1' vt1' xs' d1', .MapV kt2' vt2' ys' d2'] = true
    · have hks : ∀ k ∈ ks, kindOk K k = true := (kinds_of_ok hK h0 h1).1
      have hks' : ∀ k ∈ ks', kindOk K k = true := (kinds_of_ok hK h0' h1').1
      obtain ⟨ex1, ed1⟩ := kindEntries_of_mapOk hK hV h1
      obtain ⟨ey1, ed2⟩ := kindEntries_of_mapOk hK hV h2
      obtain ⟨ex1', ed1'⟩ := kindEntries_of_mapOk hK hV h1'
      obtain ⟨ey1', ed2'⟩ := kindEntries_of_mapOk hK hV h2'
      have hl1 := hl 1
      simp only [all_same_upto_with, Bool.and_true, Bool.and_eq_true] at hl1
      obtain ⟨s0, s1, s2⟩ := hl1
      have ek := (same_set_kind hO (by omega) hks hks').mp s0
      obtain ⟨-, ex⟩ := (same_map_kind hO (by omega) ex1 ex1' ed1 ed1').mp s1
      obtain ⟨rfl, ey⟩ := (same_map_kind hO (by omega) ey1 ey1' ed2 ed2').mp s2
      have kk : ∀ {zs : List MapEntry}, KindEntries K V zs → KindKeys K zs :=
        fun h e he => (h e he).1
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      refine .inr (.inr ⟨1, .MapV kt2 vt2 (mergeD ks xs d1 ys) d2,
        .MapV kt2' vt2' (mergeD ks' xs' d1' ys') d2, ?_⟩)
      rw [apply_merge hO hma hmb hab hks (kk ex1) (kk ey1),
        apply_merge hO hma hmb hab hks' (kk ex1') (kk ey1')]
      simp only [show ¬ (1 : Int) ≤ 0 by omega, ite_false, decide_true, Bool.true_and,
        decide_eq_true_eq]
      intro n
      by_cases hn : n ≤ 0
      · rw [same_upto_with.eq_def]; simp [hn]
      have hm : ∀ {ks : List Value} {xs ys : List MapEntry} {d1 : Value},
          (∀ k ∈ ks, kindOk K k = true) → KindEntries K V xs → KindEntries K V ys →
          kindOk V d1 = true → KindEntries K V (mergeD ks xs d1 ys) := by
        intro ks xs ys d1 hks hxs hys hd e he
        rcases mem_mergeD he with he | ⟨k, hk, rfl⟩
        · exact hys e he
        · exact ⟨hks k hk, lookD_kind hd hxs⟩
      refine (same_map_kind hO (by omega) (hm hks ex1 ey1 ed1) (hm hks' ex1' ey1' ed1') ed2
        ed2).mpr ⟨rfl, fun k => ?_⟩
      simp only [mergeD, lookD_merge]
      by_cases hk : k ∈ ks
      · have hk' : k ∈ ks' := (ek k).mp hk
        simp only [hk, hk', ite_true]
        exact ex k
      · have hk' : k ∉ ks' := fun h => hk ((ek k).mpr h)
        simp only [hk, hk', ite_false]
        exact ey k
    · simp [hl]

/-- Inox types the interpretation at the type of the function, where the oracle admits it. -/
theorem det_has_type_merge {K V s : Ty} (hadm : MergeAdm O P K V) (hK : keyTy K = true)
    (hV : keyTy V = true) (hs : BinderOk P s K) {x y m0 a0 b0 m a b : Id} (hma : m ≠ a)
    (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0) (hxb : x ≠ b0)
    (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0)
    (hab0 : a0 ≠ b0) :
    O.Det (.has_type P (.Env [] []) (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
      (mergeTy K V s x y m0 a0 b0)) true :=
  Oracle.Det.step fun qa hqa => by
    have e1 := hqa _ _ (det_pi_merge hO (P := P) hK hV hs hma hmb hab hxy hxm hxa hxb hym hya hyb
      hma0 hmb0 hab0)
    have e2 := hqa _ _ (det_terminates_merge hO (P := P) hK hV (m0 := m0) (a0 := a0) (b0 := b0)
      hma hmb hab)
    have ea := admissible_merge (O := O) (s := s) (x := x) (y := y) (m0 := m0) (a0 := a0) (b0 := b0)
      hK hV hma hmb hab P (O.lambdas P)
    have ec := hqa _ _ (det_congruent_merge hO (P := P) hK hV hma hmb hab)
    simp only [Oracle.rhsWith]
    simp only [env_types, Bridge.resolve_empty hO, admitted, ea, erase_mergeTy hK hV, hadm m a b hma hmb hab, Bool.or_true, Bool.and_true]
    rw [mergeTy_eq]
    simp [e1, e2, ec, erase_mergeParams hO hK hV, erase_mergeParams_all hO hK hV]


omit hO in
theorem ofTy_set_shape {cs : List Constructor} {ss : List ADTSort} {K : Ty} {v : Value}
    (h : OfTy cs ss (.SetType K) v) : ∃ base ks, v = .SetV base ks := by
  cases h; exact ⟨_, _, rfl⟩

omit hO in
theorem ofTy_map_shape {cs : List Constructor} {ss : List ADTSort} {K V : Ty} {v : Value}
    (h : OfTy cs ss (.MapType K V) v) : ∃ kt vt es d, v = .MapV kt vt es d := by
  cases h; exact ⟨_, _, _, _, rfl⟩

omit hO in
theorem ofTy_kinds {cs : List Constructor} {ss : List ADTSort} {K V : Ty} (hK : keyTy K = true)
    {base kt vt : Ty} {ks : List Value} {es : List MapEntry} {d : Value}
    (hs : OfTy cs ss (.SetType K) (.SetV base ks)) (hm : OfTy cs ss (.MapType K V) (.MapV kt vt es d)) :
    (∀ k ∈ ks, kindOk K k = true) ∧ KindKeys K es := by
  cases hs with | set h _ _ =>
  cases hm with | map hk _ _ _ _ _ =>
  exact ⟨fun k hk' => ofTy_kind hK (h k hk'), fun ⟨a, b⟩ he => ofTy_kind hK (hk a b he)⟩

/-- The interpretation is a function value of the type of the function, as `FunTyped` asks. -/
theorem funTyped_merge {R : InputRead} {K V s : Ty}
    (hK : keyTy K = true) (hV : keyTy V = true) (hs : BinderOk R.program s K)
    {x y m0 a0 b0 m a b : Id}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0)
    (hxb : x ≠ b0) (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0)
    (hab0 : a0 ≠ b0) :
    FunTyped O R (mergeTy K V s x y m0 a0 b0)
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) := by
  refine ⟨?_, ?_⟩
  · simp only [admissible_merge hK hV hma hmb hab]
  rw [mergeTy_eq]
  refine ⟨⟨_, _, _, rfl, ?_⟩, ?_⟩
  · simp only [env_types, erase_mergeParams_all hO hK hV, erase_mergeParams hO hK hV]
  intro vs hvs qa _ n r happ
  have hargs := args_ofTy hvs
  obtain ⟨v1, v2, v3, rfl, o1, o2, o3⟩ : ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      OfTy R.ctors R.sorts (.SetType K) v1 ∧ OfTy R.ctors R.sorts (.MapType K V) v2 ∧
      OfTy R.ctors R.sorts (.MapType K V) v3 := by
    simp only [mergeParams, param_types] at hargs
    match vs, hargs with
    | [v1, v2, v3], .cons o1 (.cons o2 (.cons o3 .nil)) => exact ⟨v1, v2, v3, rfl, o1, o2, o3⟩
  obtain ⟨base, ks, rfl⟩ := ofTy_set_shape o1
  obtain ⟨kt1, vt1, xs, d1, rfl⟩ := ofTy_map_shape o2
  obtain ⟨kt2, vt2, ys, d2, rfl⟩ := ofTy_map_shape o3
  obtain ⟨hks, hxs⟩ := ofTy_kinds hK o1 o2
  obtain ⟨-, hys⟩ := ofTy_kinds hK o1 o3
  rw [apply_merge hO hma hmb hab hks hxs hys] at happ
  split at happ
  · cases happ
  cases happ
  refine ⟨ofTy_merge hK o1 o2 o3, fun hpt => ?_⟩
  have hdp : ∀ p ∈ mergeParams K V m0 a0 b0, dTy (paramTy p) = true := by
    simp [mergeParams, paramTy, dTy, hK, hV]
  have ep : O.params_have_types R.program (.Env [] []) _ (mergeParams K V m0 a0 b0) = _ :=
    hO.det (det_params hO (P := R.program) hdp (vars := [])
      [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2])
  rw [ep] at hpt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e, h0, h1, h2⟩ := paramsOk_merge hpt
  simp only [List.cons.injEq, Value.SetV.injEq, Value.MapV.injEq, and_true] at e
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩ := e
  refine ⟨[.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
    .Binding b0 (.MapV kt2 vt2 ys d2)], by simp [mergeParams, param_ids, bind_all], ?_⟩
  exact hO.det (det_refined hO (P := R.program) hK hV hs hxy hxm hxa hxb hym hya hyb
    (vars := append_env [.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
      .Binding b0 (.MapV kt2 vt2 ys d2)] [])
    (by simp [append_env, lookup_var]) (by simp [append_env, lookup_var, Ne.symm hma0])
    (by simp [append_env, lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)

end

/-! ## The check of the type of the function of merges -/

/-- The type of the function of merges, of keys and values of `keyTy`, whose bound variable is of
a type of `subKey`, or of any of `keyTy` if `skips`, where quantifiers skip stuck instances, and whose names are distinct: the check that `mergeInterp_typed` asks of the
type of the uninterpreted function. -/
def mergeTyOk (skips : Bool) (T : Ty) : Bool :=
  match T with
  | .PiType [.Param m (.SetType K), .Param a (.MapType _ V), .Param b _]
      (.RefinementType y _ (.Forall [.Param x s] _)) =>
    keyTy K && keyTy V && (subKey s K || (skips && keyTy s)) && decide [x, y, m, a, b].Nodup &&
      tyBeq T (mergeTy K V s x y m a b)
  | _ => false

theorem mergeTyOk_spec {P : Program} {T : Ty} (h : mergeTyOk (partialFns P) T = true) :
    ∃ K V s x y m a b, T = mergeTy K V s x y m a b ∧ keyTy K = true ∧ keyTy V = true ∧
      BinderOk P s K ∧ [x, y, m, a, b].Nodup := by
  unfold mergeTyOk at h
  split at h
  · next m K a _ V b _ y _ x s _ =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hK, hV⟩, hs⟩, hn⟩, he⟩ := h
    exact ⟨K, V, s, x, y, m, a, b, tyBeq_eq _ _ he, hK, hV, by
      rcases hs with hs | ⟨hs, hk⟩
      · exact ⟨(subKey_keyTy hs).1, .inl hs⟩
      · exact ⟨hk, .inr hs⟩, hn⟩
  · cases h

/-! ## The interpretation is typed -/

/-- The interpretation of the function of merges as the merge of its parameters `m`, `a` and
`b` is typed at the type `T` of the function, as `InputRead.InterpsTyped` asks of each
interpretation: where `T` passes `mergeTyOk`, the closure that the interpretation is at `T` is a
function value of `T` for `FunTyped`, and Inox types it so. -/
theorem mergeInterp_typed (hO : O.Sound) {R : InputRead}
    (hadm : ∀ K V, keyTy K = true → keyTy V = true → MergeAdm O R.program K V) {T : Ty}
    (hT : mergeTyOk (partialFns R.program) T = true) {m a b : Id} (hn : [m, a, b].Nodup) :
    FunTyped O R T (interpClosure T [m, a, b] (mergeBody m a b)) ∧
      O.has_type R.program (.Env [] []) (interpClosure T [m, a, b] (mergeBody m a b)) T = true := by
  obtain ⟨K, V, s, x, y, m0, a0, b0, rfl, hK, hV, hs, hn0⟩ := mergeTyOk_spec hT
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hn hn0
  obtain ⟨⟨hma, hmb⟩, hab⟩ := hn
  obtain ⟨⟨hxy, hxm, hxa, hxb⟩, ⟨hym, hya, hyb⟩, ⟨hma0, hmb0⟩, hab0⟩ := hn0
  simp only [interpClosure_merge]
  exact ⟨funTyped_merge hO hK hV hs hma hmb hab hxy hxm hxa hxb hym hya hyb hma0 hmb0 hab0,
    hO.det (det_has_type_merge hO (hadm _ _ hK hV) hK hV hs hma hmb hab hxy hxm hxa hxb hym hya hyb
      hma0 hmb0 hab0)⟩

/-- The keys of a type of the function of merges are of a type whose values Inox keeps distinct in
the sets and maps that it checks closures with (`eq_prim`). -/
def mergeKeysPrim : Ty → Bool
  | .PiType (.Param _ (.SetType K) :: _) _ => match K with
    | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ | .TypeParameter _ => true
    | _ => false
  | _ => false

/-- The results of the merge are of the type of the result of the function, at all the arguments that
are of the types of its parameters as closures check them, where the keys are of `mergeKeysPrim`. -/
theorem mergeInterp_refined (hO : O.Sound) {R : InputRead} {T : Ty}
    (hT : mergeTyOk (partialFns R.program) T = true) (hk : mergeKeysPrim T = true) {m a b : Id}
    (hn : [m, a, b].Nodup) :
    ResultsRefined O R T (interpClosure T [m, a, b] (mergeBody m a b)) := by
  obtain ⟨K, V, s, x, y, m0, a0, b0, rfl, hK, hV, hs, hn0⟩ := mergeTyOk_spec hT
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hn hn0
  obtain ⟨⟨hma, hmb⟩, hab⟩ := hn
  obtain ⟨⟨hxy, hxm, hxa, hxb⟩, ⟨hym, hya, hyb⟩, ⟨hma0, hmb0⟩, hab0⟩ := hn0
  simp only [interpClosure_merge]
  intro vs hvs n r happ
  have hargs := args_tcv hvs
  simp only [mergeTy, paramTys, param_types, erase_all, erase, erase_key hK, erase_key hV] at hargs
  cases hargs with | cons t1 hargs =>
  cases hargs with | cons t2 hargs =>
  cases hargs with | cons t3 hargs =>
  cases hargs
  have hk' : ∀ v, kindOk K v = true → eq_prim v = true := by
    intro v hv
    cases K <;> simp [mergeTy, mergeKeysPrim] at hk <;> cases v <;> simp_all [kindOk, eq_prim]
  obtain ⟨base, ks, rfl, h0⟩ := setOk_of_tcv hK hk' t1
  obtain ⟨kt1, vt1, xs, d1, rfl, h1⟩ := mapOk_of_tcv hK hV hk' t2
  obtain ⟨kt2, vt2, ys, d2, rfl, h2⟩ := mapOk_of_tcv hK hV hk' t3
  have hks : ∀ k ∈ ks, kindOk K k = true := fun k hk => keyOk_kind hK ((setOk_spec h0).2.1 k hk)
  have hxs : KindKeys K xs := fun e he => keyOk_kind hK ((mapOk_spec h1).2.2.2.1 e he).1
  have hys : KindKeys K ys := fun e he => keyOk_kind hK ((mapOk_spec h2).2.2.2.1 e he).1
  rw [← apply_with_answer_eq, apply_merge hO hma hmb hab hks hxs hys] at happ
  split at happ
  · cases happ
  cases happ
  intro bs hbs
  simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
  subst hbs
  exact hO.det (det_refined hO (P := R.program) hK hV hs hxy hxm hxa hxb hym hya hyb
    (by simp [append_env, lookup_var]) (by simp [append_env, lookup_var, Ne.symm hma0])
    (by simp [append_env, lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)

/-! ## Inputs whose uninterpreted functions are those of merges -/

/-- An interpretation that is the merge of its three distinct parameters. -/
def mergeInterpOk : Interpretation → Bool
  | .Interpretation _ _ ps (.MapMerge (.Variable m) (.Variable a) (.Variable b)) =>
    decide (ps = [m, a, b]) && decide [m, a, b].Nodup
  | _ => false

theorem mergeInterpOk_spec {f : Id} {tps : List Ty} {ps : List Id} {b : Expr}
    (h : mergeInterpOk (.Interpretation f tps ps b) = true) :
    ∃ m a c, ps = [m, a, c] ∧ b = mergeBody m a c ∧ [m, a, c].Nodup := by
  unfold mergeInterpOk at h
  split at h
  · next m a c heq =>
    cases heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨m, a, c, h.1, rfl, h.2⟩
  · simp at h

/-- The interpretations `is` are merges, and the uninterpreted functions of `R` that they interpret are
of the type of a function of merges at the type arguments of each. -/
def mergesTypedCheck (R : InputRead) (is : List Interpretation) : Bool :=
  is.all fun i => mergeInterpOk i && match i with
    | .Interpretation f tps _ _ => R.unintTys.all fun (g, tparams, T) =>
      g != f || tparams.length != tps.length ||
        let T' := tyAt (tparams.zip tps) T
        mergeTyOk (!R.total) T' && (!R.total || mergeKeysPrim T')

/-- The interpretations `is` are merges that are typed (`mergesTypedCheck`), and the uninterpreted
functions of `R` have type parameters: then `is` is typed as `InputRead.InterpsTyped` asks, where the
contracts of `R` hold (`interpsTyped_of_merges`). -/
def mergesOnlyCheck (R : InputRead) (is : List Interpretation) : Bool :=
  R.unintTys.all (fun (_, tparams, _) => !tparams.isEmpty) && mergesTypedCheck R is

/-- `mergesOnlyCheck`, where the functions of the input have no contracts to hold. -/
def interpsTypedCheck (R : InputRead) (is : List Interpretation) : Bool :=
  R.contracts.isEmpty && mergesOnlyCheck R is

theorem partialFns_program (R : InputRead) : partialFns R.program = !R.total := by
  unfold InputRead.program; cases R.total <;> rfl

/-- The merges of `mergesTypedCheck` are of the types of the uninterpreted functions that they interpret,
whatever the interpretations of the input. -/
theorem mergesTyped_of_check (hO : O.Sound) {R : InputRead} {is : List Interpretation}
    (hadm : ∀ K V, keyTy K = true → keyTy V = true → MergeAdm O R.program K V)
    (h : mergesTypedCheck R is = true) {f : Id} {tparams : List Id} {T : Ty}
    (hf : (f, tparams, T) ∈ R.unintTys) {tps : List Ty} {ps : List Id} {b : Expr}
    (hb : Interpretation.Interpretation f tps ps b ∈ is) (hl : tparams.length = tps.length) :
    let T' := tyAt (tparams.zip tps) T
    FunTyped O R T' (interpClosure T' ps b) ∧
      O.has_type R.program (.Env [] []) (interpClosure T' ps b) T' = true ∧
      (R.total = true → ResultsRefined O R T' (interpClosure T' ps b)) := by
  simp only [mergesTypedCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hm, hT⟩ := h _ hb
  obtain ⟨m, a, c, rfl, rfl, hn⟩ := mergeInterpOk_spec hm
  have hT := hT _ hf
  simp only [bne_self_eq_false, hl, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hT
  have hT1 : mergeTyOk (partialFns R.program) (tyAt (tparams.zip tps) T) = true := by
    rw [partialFns_program]; exact hT.1
  obtain ⟨h1, h2⟩ := mergeInterp_typed hO hadm hT1 hn
  refine ⟨h1, h2, fun ht => mergeInterp_refined hO hT1 (hT.2.resolve_left ?_) hn⟩
  simpa using ht

theorem interpsTyped_of_merges (hO : O.Sound) {R : InputRead} {is : List Interpretation}
    (hadm : ∀ K V, keyTy K = true → keyTy V = true → MergeAdm O { R with interps := is }.program K V)
    (h : mergesOnlyCheck R is = true) (hC : InputRead.ContractsHold O { R with interps := is }) :
    InputRead.InterpsTyped O { R with interps := is } := by
  simp only [mergesOnlyCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hu, hi⟩ := h
  refine ⟨hC, fun f T hf => ?_, fun f tparams T hf tps ps b hb hl =>
    mergesTyped_of_check (R := { R with interps := is }) hO hadm hi hf hb hl⟩
  have := hu _ hf
  simp at this

theorem interpsTyped_of_check (hO : O.Sound) {R : InputRead} {is : List Interpretation}
    (hadm : ∀ K V, keyTy K = true → keyTy V = true → MergeAdm O { R with interps := is }.program K V)
    (h : interpsTypedCheck R is = true) :
    InputRead.InterpsTyped O { R with interps := is } := by
  simp only [interpsTypedCheck, Bool.and_eq_true, List.isEmpty_iff] at h
  refine interpsTyped_of_merges hO hadm h.2 fun c hm => ?_
  have hm : c ∈ R.contracts := hm
  rw [h.1] at hm; cases hm

end Inox.BagInput.MergeTyped
