/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.SameTcv
import Inox.Joined.SameUpto
import Inox.Joined.StepCtx

/-!
# The types of the arguments that the steps go into

Type-checked closures take arguments that are the same to results that are (`same_results`), at the
types whose values are told apart by what evaluation finds of them (`SameTy`). `stepTy` checks this:
first-order types, tuples, functions of parameters of any types, and datatypes without an equality
of their own, recursive ones and those with fields of function types included.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The types that `SameTy` asks of the parts of the type `T`, or nothing if `T` isn't of the kinds
of types that it is for. `E` are the first-order sorts. -/
def typeParts (cs : List Constructor) (ss : List ADTSort) (E : List Id) (T : Ty) : Option (List Ty) :=
  if foTy ss E T then some []
  else match T with
    | .TupleType Ts => some Ts
    | .FunctionType _ U => some [U]
    | .ADTType s tps => if sortEq ss s then none else
      some (cs.flatMap fun | .Constructor c _ _ => match ctorTys cs ss s tps c with
        | some Fs => erase_all Fs
        | none => [])
    | _ => none

/-- The types `V` with the types `Ts` and their parts, at any depth, in at most `n` steps. -/
def partsFrom (cs : List Constructor) (ss : List ADTSort) (E : List Id) :
    Nat → List Ty → List Ty → List Ty
  | 0, V, _ | _ + 1, V, [] => V
  | n + 1, V, T :: Ts =>
    if V.any (ebeq T) then partsFrom cs ss E n V Ts
    else partsFrom cs ss E n (T :: V) ((typeParts cs ss E T).getD [] ++ Ts)

/-- Whether the values of the type are told apart by what evaluation finds of them (`SameTy`). -/
def stepTy (cs : List Constructor) (ss : List ADTSort) (E : List Id) (T : Ty) : Bool :=
  let V := partsFrom cs ss E 1000 [] [T]
  V.any (ebeq T) && V.all fun U => match typeParts cs ss E U with
    | some Us => Us.all fun W => V.any (ebeq W)
    | none => false

theorem mem_of_ebeq {V : List Ty} {T : Ty} (h : V.any (ebeq T) = true) : T ∈ V := by
  obtain ⟨U, hU, h⟩ := List.any_eq_true.1 h
  rwa [ebeq_sound h]

section
variable {O : Oracle} {P : Program}

theorem sameTy_of_step (hA : ∀ Ts, ArgsTold O P Ts) {T : Ty}
    (h : stepTy (pCs P) (pSs P) (foSorts (pCs P) (pSs P)) T = true) : SameTy O P T := by
  simp only [stepTy, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨(· ∈ partsFrom (pCs P) (pSs P) (foSorts (pCs P) (pSs P)) 1000 [] [T]), mem_of_ebeq h1,
    fun U hU => ?_⟩
  have h := List.all_eq_true.1 h2 U hU
  split at h
  swap
  · cases h
  next Us hUs =>
  have hm := fun W hW => mem_of_ebeq (List.all_eq_true.1 h W hW)
  unfold typeParts at hUs
  split at hUs
  · next hf => exact .fo hf
  · split at hUs
    · cases hUs; exact .tuple hm
    · cases hUs; exact .fn (hA _) (hm _ (.head _))
    · split at hUs
      · cases hUs
      · next hs =>
        cases hUs
        refine .adt (by simpa using hs) fun c Fs hF V hV => hm V (List.mem_flatMap.2 ?_)
        cases hc : lookup_ctor (pCs P) c with
        | Ok k =>
          obtain ⟨hk, _, _, rfl⟩ := Inox.Simplified.lookup_ctor_mem hc
          exact ⟨_, hk, by simpa only [hF] using hV⟩
        | _ => simp [ctorTys, hc] at hF
    · cases hUs

/-- **Function values are congruent for the steps**: type-checked closures between types of `stepTy`
take arguments that are the same to results that are. -/
theorem congr_stepTy (hO : O.Sound) :
    Congr O P (stepTy (pCs P) (pSs P) (foSorts (pCs P) (pSs P))) := by
  intro Ts U ps b e hT hU hf vs ws hv hw h
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest (mixAns O P)
  have hf' : TCV (O.withAnswers (mixAns O P)) P (.FunctionType Ts U) (.ClosureV ps b e) := tcv_oracle hf
  have hA : ∀ Ts, ArgsTold (O.withAnswers (mixAns O P)) P Ts := fun Ts xs => have_mix
  rw [tcv_params hS hf'] at hv hw
  exact same_results hS (callMono_withAnswers hO _) (applyMono_withAnswers hO _)
    (sameUpto_sameR hS) hf' (fun T h => sameTy_of_step hA (hT T h)) (sameTy_of_step hA hU)
    ((hA Ts _).1 hv) ((hA Ts _).1 hw) h

end

end Inox.Joined
