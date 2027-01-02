/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInoxOps

@[expose] public section

/-!
# What the refinements of Inox's calls are made of

The refinement of a call typed by truth is its function's template at the call's arguments, its binders renamed
(`inoxOps`, `typingByTruth`). It mentions what the call does and what the template does: the functions that the
template calls, its literals and its binders (`inoxOps_truth_madeOf`). So the facts that `Good.truthFree` and
`Good2.truth` ask of the refinements hold of Inox's operations where the templates mention no name of a fresh symbol
(`RefsNamed`: the declaration's own symbols are no fresh names), and where the symbols that the generator's context
makes and its blockers are fresh symbols (`inoxOps_good2_truth`, `inoxOps_good_truthFree`).

`example_truth` shows a refinement with a quantifier, a call of another function and a literal that meets them.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh InoxOps

/-- **The names of the declarations are no fresh names**: the templates of the refinements mention none. -/
def RefsNamed (refs : Refs) : Prop :=
  ∀ s r, refs s = some r → ∀ d, (mentionsName d r.2.1 = true ∨ mentionsName d r.2.2 = true) → isFreshName d = false

theorem MadeOf.mono {D D' : native_String → Prop} {t h : SmtTerm} (hm : MadeOf D t h) (hD : ∀ d, D d → D' d) :
    MadeOf D' t h :=
  ⟨fun d T hu => (hm.parts d T hu).imp_left (hD d), fun d hd => (hm.names d hd).imp_left (hD d)⟩

section
variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}

/-- **The refinements of a call typed by truth are made of the call and of the names of its function's templates.** -/
theorem inoxOps_truth_madeOf {t h f : SmtTerm} (ht : (inoxOps heads refs bnd).truthOf t = some (h, f)) :
    ∃ s r, refs s = some r ∧ MadeOf (fun d => mentionsName d r.2.1 = true ∨ mentionsName d r.2.2 = true) t h ∧
      MadeOf (fun d => mentionsName d r.2.1 = true ∨ mentionsName d r.2.2 = true) t f := by
  simp only [inoxOps] at ht
  split at ht
  · rename_i g y
    split at ht
    · rename_i s U k _
      split at ht
      · cases hr : refs s with
        | none => simp [hr] at ht
        | some r =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact ⟨s, r, hr, (madeOf_instance _).mono fun _ => .inl, (madeOf_instance _).mono fun _ => .inr⟩
      · cases ht
    · cases ht
  · cases ht

/-- **`Good2.truth` of Inox's operations**, where the templates mention no fresh names and the context's symbols and
blockers are fresh symbols. -/
theorem inoxOps_good2_truth (X : Ctx) (hrefs : RefsNamed refs) (hmade : ∀ d, X.made d = true → isFreshName d = true)
    (hB : ∀ d T, X.isB (.UConst d T) → isFreshName d = true) :
    ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) → ∃ D : native_String → Prop,
      (∀ d, D d → X.made d = false ∧ ∀ T, ¬ X.isB (.UConst d T)) ∧ MadeOf D t h ∧ MadeOf D t f := by
  intro t h f ht
  obtain ⟨s, r, hr, hh, hf⟩ := inoxOps_truth_madeOf ht
  refine ⟨_, fun d hd => ?_, hh, hf⟩
  have hn := hrefs s r hr d hd
  refine ⟨?_, fun T hb => ?_⟩
  · cases e : X.made d
    · rfl
    · rw [hmade d e] at hn; cases hn
  · rw [hB d T hb] at hn; cases hn

/-- **`Good.truthFree` of Inox's operations**, where the templates mention no fresh names and the blockers that the
terms may not mention are fresh symbols. -/
theorem inoxOps_good_truthFree (isC : SmtTerm → Prop) (hrefs : RefsNamed refs)
    (hC : ∀ d T, isC (.UConst d T) → isFreshName d = true) :
    ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) → ∃ D : native_String → Prop,
      (∀ d T, D d → ¬ isC (.UConst d T)) ∧ PartsOf D t h ∧ PartsOf D t f := by
  intro t h f ht
  obtain ⟨s, r, hr, hh, hf⟩ := inoxOps_truth_madeOf ht
  refine ⟨_, fun d T hd hc => ?_, hh.parts, hf.parts⟩
  have hn := hrefs s r hr d hd
  rw [hC d T hc] at hn; cases hn

/-- The substitution of the parameters `ps` at the arguments of the call `t`. -/
def argSubst (ps : List (native_String × SmtType)) (t : SmtTerm) : List (native_String × SmtType × SmtTerm) :=
  (ps.zip (spineOf t).2).map fun q => (q.1.1, q.1.2, q.2)

/-- **The check that the refinements of a call capture no variable**, for the driver to run on each call typed by
truth: at the call's arguments, neither the substitution of either template (`noCaptureB`) nor the renaming of its
binders (`avoidB`) captures a variable. -/
def truthNoCaptureB (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) (t : SmtTerm) : Bool :=
  match t with
  | .Apply f _ => match spine f with
    | (.UConst s _, k) =>
      if heads.contains (s, k + 1) && !isFreshName s then
        match refs s with
        | some r =>
          noCaptureB [] (argSubst r.1 t) r.2.1 && noCaptureB [] (argSubst r.1 t) r.2.2 &&
            avoidB (bnd t) [] (substSmt (argSubst r.1 t) r.2.1) &&
            avoidB (bnd t) [] (substSmt (argSubst r.1 t) r.2.2)
        | none => true
      else true
    | _ => true
  | _ => true

/-- **The refinements of a call that passes the check keep the free variables of its arguments**: a variable free in the
argument of a parameter that a template mentions is free in the refinement of that template. -/
theorem inoxOps_truth_keeps_freeVars {t h f : SmtTerm} (hc : truthNoCaptureB heads refs bnd t = true)
    (ht : (inoxOps heads refs bnd).truthOf t = some (h, f)) :
    ∃ s r, refs s = some r ∧
      (∀ p P q, Inox.Fresh.mentions p P r.2.1 = true → q ∈ freeVars (substConst (argSubst r.1 t) p P) →
        q ∈ freeVars h) ∧
      (∀ p P q, Inox.Fresh.mentions p P r.2.2 = true → q ∈ freeVars (substConst (argSubst r.1 t) p P) →
        q ∈ freeVars f) := by
  obtain ⟨⟨g, y, rfl⟩, -⟩ := InoxOps.truthOf_call (heads := heads) (refs := refs) (bnd := bnd) (by rw [ht]; rfl)
  · rcases hsp : spine g with ⟨hd, k⟩
    cases hd
    case UConst s U =>
      simp only [inoxOps, hsp] at ht
      simp only [truthNoCaptureB, hsp] at hc
      by_cases hhd : (heads.contains (s, k + 1) && !isFreshName s) = true
      · simp only [hhd, ite_true] at ht hc
        cases hr : refs s with
        | none => simp [hr] at ht
        | some r =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          simp only [hr, Bool.and_eq_true] at hc
          obtain ⟨rfl, rfl⟩ := ht
          exact ⟨s, r, hr, fun p P q hm hq => instance_keeps_freeVars hc.1.1.1 hc.1.2 hm hq,
            fun p P q hm hq => instance_keeps_freeVars hc.1.1.2 hc.2 hm hq⟩
      · rw [Bool.not_eq_true] at hhd
        simp only [hhd, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
    all_goals (simp only [inoxOps, hsp] at ht; cases ht)

/-- Arguments without free variables pass the substitution's half of the check. -/
theorem noCaptureB_argSubst_closed {ps : List (native_String × SmtType)} {t τ : SmtTerm}
    (ht : ∀ a ∈ (spineOf t).2, freeVars a = []) : noCaptureB [] (argSubst ps t) τ = true :=
  noCaptureB_of_closed fun e he => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ht _ (List.of_mem_zip hq).2

end

/-! ## A refinement with a quantifier, a call and a literal

`f(x)` of the type `{ r | r == ∀ y. g(y, x) >= 0 }`: its templates are `p` and `!p` of the quantifier `p`, which the
checker reads as `¬∃y. ¬(g(y, x) >= 0)`. At the call `f(a)` its binder `y` is renamed `y!1`. -/

namespace Example

/-- A name. -/
def nm (s : String) : native_String := s.toList.map Char.toNat

/-- The quantifier of the refinement of `f`, of its parameter `x`. -/
def quant (y : native_String) (x : SmtTerm) : SmtTerm :=
  .not (.exists y .Int (.not (.geq (.Apply (.Apply (.UConst (nm "g") (.FunType .Int (.FunType .Int .Int)))
    (.Var y .Int)) x) (.Numeral 0))))

def refs : Refs := fun s =>
  if s = nm "f" then some ([(nm "x", .Int)], quant (nm "y") (.UConst (nm "x") .Int),
    .not (quant (nm "y") (.UConst (nm "x") .Int))) else none

def heads : List (native_String × Nat) := [(nm "f", 1), (nm "g", 2)]

def bnd : Binders := fun _ y => y ++ nm "!1"

/-- The call `f(a)`. -/
def call : SmtTerm := .Apply (.UConst (nm "f") (.FunType .Int .Bool)) (.UConst (nm "a") .Int)

/-- **The call is typed by truth**, with the quantifier at `a`, its binder renamed. -/
theorem truthOf_call :
    (inoxOps heads refs bnd).truthOf call =
      some (quant (nm "y!1") (.UConst (nm "a") .Int), .not (quant (nm "y!1") (.UConst (nm "a") .Int))) := by
  decide

theorem mentionsName_quant {d : native_String} (h : mentionsName d (quant (nm "y") (.UConst (nm "x") .Int)) = true) :
    d = nm "g" ∨ d = nm "x" := by
  simp only [quant, mentionsName, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> simp [h]

/-- The templates of `f` mention no fresh name: only the function `g` that they call and the parameter `x`. -/
theorem refsNamed : RefsNamed refs := by
  intro s r hr d hd
  unfold refs at hr
  split at hr
  · cases hr
    have : d = nm "g" ∨ d = nm "x" := by
      rcases hd with hd | hd
      · exact mentionsName_quant hd
      · exact mentionsName_quant (by simpa [mentionsName] using hd)
    rcases this with rfl | rfl <;> decide
  · cases hr

/-- A context whose symbols are the fresh ones, and whose blockers are fresh `b` symbols. -/
def ctx : Ctx where
  isB u := ∃ n, u = .UConst (freshName n "b") .Bool
  idx d := if isFreshName d then some 0 else none
  k0 := 0

/-- **`Good2.truth` holds of the refinement of `f`**, a real one: the call is typed by truth, and its refinement is made
of the call and of the names of `f`'s templates, which are no symbols of the context and no blockers. -/
theorem good2_truth : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) → ∃ D : native_String → Prop,
    (∀ d, D d → ctx.made d = false ∧ ∀ T, ¬ ctx.isB (.UConst d T)) ∧ MadeOf D t h ∧ MadeOf D t f :=
  inoxOps_good2_truth ctx refsNamed
    (fun d h => by
      unfold Ctx.made at h
      cases e : isFreshName d
      · simp [ctx, e] at h
      · rfl)
    (fun d T ⟨n, h⟩ => by cases h; exact isFreshName_freshName n "b")

/-- The call passes the check that its refinements capture no variable. -/
theorem noCapture_call : truthNoCaptureB heads refs bnd call = true := by decide

/-- The refinement at the call mentions the function `g` that it calls, which its declaration brings. -/
theorem mentions_g : mentionsName (nm "g") (quant (nm "y!1") (.UConst (nm "a") .Int)) = true := by decide

end Example

end Inox.Rules.Coverage.Gen
