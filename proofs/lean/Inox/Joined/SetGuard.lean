/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.TypingOf
import Inox.Bridge.SetBinders

/-!
# Typing symbols of sets and maps

A typing symbol of the query whose parameter is a set or a map of primitive values is a guard of
the model (`GuardOk`) whatever type of the input it is the typing of: every SMT value of its sort
is that of a set or a map without duplicates (`dedupTr`), which the program of the query types at
that sort (`set_guard`, `map_guard`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The list `xs` without the elements whose values of `f` come earlier. -/
noncomputable def dedupTr {α β : Type} (f : α → β) : List α → List α
  | [] => []
  | x :: xs => open Classical in x :: (dedupTr f xs).filter (fun y => !decide (f y = f x))

theorem dedupTr_sub {α β : Type} (f : α → β) :
    ∀ {xs : List α} {y : α}, y ∈ dedupTr f xs → y ∈ xs
  | [], _, h => by simp [dedupTr] at h
  | x :: xs, y, h => by
    simp only [dedupTr, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨h, -⟩
    · exact .head _
    · exact .tail _ (dedupTr_sub f h)

theorem dedupTr_cover {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ y ∈ dedupTr f xs, f y = f x
  | x :: xs, z, h => by
    classical
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨z, by simp [dedupTr], rfl⟩
    · by_cases hz : f z = f x
      · exact ⟨x, by simp [dedupTr], hz.symm⟩
      · obtain ⟨y, hy, he⟩ := dedupTr_cover f h
        refine ⟨y, ?_, he⟩
        simp only [dedupTr, List.mem_cons, List.mem_filter]
        exact .inr ⟨hy, by simp [he, hz]⟩

theorem dedupTr_nodup {α β : Type} (f : α → β) :
    ∀ xs : List α, ((dedupTr f xs).map f).Nodup
  | [] => by simp [dedupTr]
  | x :: xs => by
    classical
    simp only [dedupTr, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨-, hy⟩, he⟩
      simp [he] at hy
    · exact (dedupTr_nodup f xs).sublist (List.Sublist.map _ List.filter_sublist)

variable [FunTyping] [FunCodes]

/-- The SMT values of a sort of sets of primitive values are those of sets of distinct values,
which the program `P` types at the sort in every environment. -/
theorem set_guard {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data}
    (hD : DataOk D) (hPD : ProgData D P) {E : Ty} (hE : QPrimTy E) {w : Value}
    (hw : HasV D w (.SetType E)) :
    ∃ u, trV D u = trV D w ∧ HasV D u (.SetType E) ∧ ∀ env', O.has_type P env' u (.SetType E) = true := by
  classical
  obtain ⟨B, xs, rfl, hB, hF, hxs⟩ := hasV_set hw
  have hSE : SetEl D E := by
    simp only [HasV] at hw
    exact hw.2.1.2
  have hEe : erase E = E := erase_frag hF
  let ys := dedupTr (trV D) xs
  have hys : ∀ y ∈ ys, HasV D y E := fun y hy => hxs y (dedupTr_sub _ hy)
  refine ⟨.SetV E ys, ?_, hasV_set_of hF hSE hys, fun env' => ?_⟩
  · have h1 : trV D (.SetV B xs) = trV D (.SetV E xs) := by simp only [trV, hB, hEe]
    rw [h1]
    refine (trV_set_eq hD hF hys hxs).mpr fun s => ?_
    simp only [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, dedupTr_sub _ hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := dedupTr_cover (trV D) hx
      exact ⟨y, hy, he⟩
  · have hEq : EqTy D E := by
      rcases hE with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl <;> exact ⟨trivial, .inl trivial⟩
    refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨E, ys, rfl, ?_, fun y hy =>
      has_type_of_hasV_prim hO hE (hys y hy) env', 0, ?_⟩
    · rcases hE with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl <;> rw [hO.resolve]
    · rw [distinct_of_eq hO (κ := trV D) (fun a ha => no_closure_hasV hEq (hys a ha)) fun a ha b hb =>
        value_eq_hasV hD hO P hPD hEq (hys a ha) (hys b hb)]
      simpa using dedupTr_nodup (trV D) xs

omit [FunTyping] in
theorem getE_filter {D : List Data} {d k : Value} {p : MapEntry → Bool}
    (hp : ∀ e, trV D (entKey e) = trV D k → p e = true) :
    ∀ es : List MapEntry, getE D d k (es.filter p) = getE D d k es
  | [] => rfl
  | e :: es => by
    have ih := getE_filter (d := d) hp es
    by_cases hk : trV D (entKey e) = trV D k
    · simp only [List.filter_cons, hp e hk, ↓reduceIte, getE, hk]
    · by_cases he : p e = true
      · simp only [List.filter_cons, he, ↓reduceIte, getE, hk, ih]
      · simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte, getE, hk, ih]

omit [FunTyping] in
/-- The entries of keys that come earlier don't change the values of a map. -/
theorem getE_dedup {D : List Data} {d k : Value} : ∀ es : List MapEntry,
    getE D d k (dedupTr (fun e => trV D (entKey e)) es) = getE D d k es
  | [] => rfl
  | e :: es => by
    by_cases he : trV D (entKey e) = trV D k
    · simp only [dedupTr, getE, he, ↓reduceIte]
    · simp only [dedupTr, getE, he, ↓reduceIte]
      rw [getE_filter (fun e' h => by simpa using fun h' => he (h'.symm.trans h)), getE_dedup es]

/-- The SMT values of a sort of maps of primitive values are those of maps of distinct keys, which
the program `P` types at the sort in every environment. -/
theorem map_guard {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data}
    (hD : DataOk D) (hPD : ProgData D P) {A B : Ty} (hA : QPrimTy A) (hB : QPrimTy B) {w : Value}
    (hw : HasV D w (.MapType A B)) :
    ∃ u, trV D u = trV D w ∧ HasV D u (.MapType A B) ∧
      ∀ env', O.has_type P env' u (.MapType A B) = true := by
  obtain ⟨A', B', es, d, rfl, hA', hB', hFA, hFB, hKI, hd, hes⟩ := hasV_map hw
  have hEq : ∀ {E : Ty}, QPrimTy E → EqTy D E := by
    rintro E (rfl | rfl | ⟨sg, wd, rfl⟩ | rfl) <;> exact ⟨trivial, .inl trivial⟩
  have hr : ∀ {E : Ty} (env' : Env), QPrimTy E → O.resolve (env_types env') E = E := by
    rintro E env' (rfl | rfl | ⟨sg, wd, rfl⟩ | rfl) <;> rw [hO.resolve]
  let ys := dedupTr (fun e => trV D (entKey e)) es
  have hys : ∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) B := fun e he =>
    hes e (dedupTr_sub _ he)
  refine ⟨.MapV A B ys d, ?_,
    hasV_map_of' (erase_frag hFA) (erase_frag hFB) hFA hFB hKI (hEq hA) (hEq hB) hd hys, fun env' => ?_⟩
  · have h1 : trV D (.MapV A' B' es d) = trV D (.MapV A B es d) := by
      simp only [trV, hA', erase_frag hFA]
    rw [h1]
    exact (trV_map_eq hD hFA hKI hd hd hys hes).mpr ⟨rfl, fun k _ => by rw [getE_dedup]⟩
  · refine (Inox.Lowered.has_type_map hO hTW).mpr ⟨A, B, ys, d, rfl, ?_, ?_,
      has_type_of_hasV_prim hO hB hd env', fun a b hab => ⟨has_type_of_hasV_prim hO hA (hys _ hab).1 env',
        has_type_of_hasV_prim hO hB (hys _ hab).2 env'⟩, 0, ?_⟩
    · rw [hr _ hA]
    · rw [hr _ hB]
    · classical
      have hks := keys_hasV hys
      rw [distinct_of_eq hO (κ := trV D) (fun a ha => no_closure_hasV (hEq hA) (hks a ha))
        fun a ha b hb => value_eq_hasV hD hO P hPD (hEq hA) (hks a ha) (hks b hb)]
      refine congrArg _ (decide_eq_true ?_)
      rw [Inox.Bridge.map_keys_eq, List.map_map]
      exact dedupTr_nodup (fun e => trV D (entKey e)) es

end Inox.Joined
