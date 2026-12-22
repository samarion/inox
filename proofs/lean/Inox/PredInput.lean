/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input
import Inox.Refined

/-!
# The predicates of refined types of an input

`Base` assumes that a predicate that refines a type on values that hold bags has the truth of what the
encoder makes of it (`Base.refined`). `Coverage.base` proves it for a coverage of a certificate from
`predsCheck`: the predicates are encodings for the signature `CSig.low`, whose functions have values where
their encodings do. So the theorems on a coverage need `Base` only for its signature without predicates.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing

theorem entryAt_filter {β : Type} {l : List (Id × List Nat × β)} {p : Id → List Nat → Bool} {f : Id}
    {is : List Nat} {x : β} (h : entryAt (l.filter fun e => p e.1 e.2.1) f is = some x) :
    entryAt l f is = some x := by
  unfold entryAt at h ⊢
  rw [List.find?_filter] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨hq, rfl, rfl⟩ := hp
  refine Option.map_eq_some_iff.2 ⟨e, ?_, rfl⟩
  rw [← he]
  congr 1
  funext a
  by_cases h1 : a.1 = e.1 <;> by_cases h2 : a.2.1 = e.2.1 <;> simp [h1, h2, hq]

theorem entryOf_filter {β : Type} {l : List (Id × List Ty × β)} {p : Id → List Ty → Bool} {f : Id}
    {ts : List Ty} {x : β} (h : entryOf (l.filter fun e => p e.1 e.2.1) f ts = some x) :
    entryOf l f ts = some x := by
  unfold entryOf at h ⊢
  rw [List.find?_filter] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨hq, rfl, h2⟩ := hp
  cases tysEq_eq h2
  refine Option.map_eq_some_iff.2 ⟨e, ?_, rfl⟩
  rw [← he]
  congr 1
  funext a
  by_cases h1 : a.1 = e.1
  · by_cases h2 : tysEq a.2.1 e.2.1 = true
    · simp [h1, tysEq_eq h2, hq]
    · simp [h1, h2]
  · simp [h1]

/-- The functions of the signature of the predicates are what the theorems assume of them. -/
theorem Coverage.lowFuns {C : Coverage} (hC : C.Ok)
    (hb : bodiesCheck C.names (C.sig.low C.low C.lowAt) C.kinds C.defs C.scopes C.scopesAt = true)
    {O : Oracle} {Ps P : Program} {T0 : Nat → Ty} (h : C.FunsIn O Ps P T0) :
    Funs O Ps P C.names T0 (C.sig.low C.low C.lowAt).sig := by
  have hs := (C.funs hC h).2.2.2
  obtain ⟨hdefs, -, hinsts⟩ := h
  simp only [bodiesCheck, Bool.and_eq_true] at hb
  refine ⟨fun f is ks k hf => ?_, fun f is ks k hf => ?_, fun f tps ks k hf => ?_, hs⟩
  · have hall := List.all_eq_true.1 hb.1 _ (entryAt_mem hf)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd he =>
      obtain ⟨h1, h2, h3⟩ := hdefs f is ks k tparams params body body' c
        (entryAt_filter (p := fun f is => C.low.contains (f, is)) hf) hd he
      exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, h3⟩
    · cases hall
  · simp [CSig.sig, CSig.low, entryAt] at hf
  · have hall := List.all_eq_true.1 hb.2 _ (entryOf_mem hf)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd he =>
      obtain ⟨h1, h2, h3⟩ := hinsts f tps ks k tparams params body body' c
        (entryOf_filter (p := fun f tps => C.lowAt.any fun g => g.1 == f && tysEq g.2 tps) hf) hd he
      exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, h3⟩
    · cases hall

/-- What the theorems assume of the programs for the signature of a coverage holds where it does for the
signature without the predicates of refined types. -/
theorem Coverage.base {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {Ko : Value → Prop} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P C.names R E T0 Ko C.sig.noPreds.sig inv bi eq b1 b2)
    (hF : C.FunsIn O Ps P T0) : Base O Ps P C.names R E T0 Ko C.sig.sig inv bi eq b1 b2 := by
  have hp := hC.2.2.2.1
  simp only [predsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hp
  rcases hp with hp | ⟨⟨hel, hb⟩, hp⟩
  · have e : C.sig.noPreds = C.sig := by
      unfold CSig.noPreds
      rw [← hp]
    exact e ▸ hB
  have hE : ∀ i, Fo C.sig.noPreds.sig (C.sig.noPreds.sig.elemKind i) := fun i => by
    cases he : C.sig.elems[i]? with
    | some e =>
      have h1 : C.sig.noPreds.sig.elemKind i = e.1 := by simp [CSig.sig, CSig.noPreds, he]
      rw [h1]
      exact (foCheck_sound (hel e (List.mem_of_getElem? he)) : Fo C.sig.sig e.1)
    | none =>
      have h1 : C.sig.noPreds.sig.elemKind i = .elem i := by simp [CSig.sig, CSig.noPreds, he]
      rw [h1]
      exact ⟨fun _ => false, ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩, rfl⟩
  have hSo : C.sig.noPreds.sig.Ok := sigOk_sound (S := C.sig) hC.1
  have hlow : Base O Ps P C.names R E T0 Ko
      (C.sig.noPreds.sig.under (C.sig.low C.low C.lowAt).sig) inv bi eq b1 b2 :=
    hB.under hE fun _ _ _ _ _ ⟨_, h, _⟩ => by cases h
  refine hB.under (S' := C.sig.sig) hE fun Te k x p p' hr tys tys' hT vars vars' v v' hv => ?_
  obtain ⟨L, hm, rfl⟩ := hr
  have h := hp _ hm
  simp only [predOk, Bool.and_eq_true] at h
  obtain ⟨A, hA, hk⟩ := foCheck_sound h.1
  refine refined_of (S := C.sig.noPreds.sig) (S' := (C.sig.low C.low C.lowAt).sig) hlow hSo
    (C.lowFuns hC hb hF) rfl ⟨⟨A, hA, hk⟩, false, ?_⟩ hT vars vars'
    ((rel_under_iff (S := C.sig.noPreds.sig) (S' := C.sig.sig) hA hk).2 hv)
  have he := encodesCheck_sound h.2
  have e : (fun y => List.lookup y [(x, k)]) = fun y => if y = x then some k else Option.none := by
    funext y
    rw [lookup_cons]
    rfl
  exact e ▸ he

end Inox.Input
