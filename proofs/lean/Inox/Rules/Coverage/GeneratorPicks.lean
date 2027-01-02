/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorSides
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The branches that the check of merged calls takes

The check of a merged call (`mergeLeaf`) puts the definitions in place with the conditionals that the literals
decide taken to their branch (`pickNorm`). Where the literals decide the condition of a branch that a guard takes
(`side_val`), the check takes that branch (`pickTop_of_condVal`), and at a merged symbol it reads its printed
meaning (`pickConst_of_head`): what `Picks` does on the template, the check does on the printed terms.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

section
variable {md : MergeDefs} {K : List (SmtTerm × Bool)}

/-- **Literals that decide a condition give it that value in the check of merged calls** (`condVal`), where a
constant has a definition. -/
theorem condVal_of_dec (hcl : clashK K = false) {t : SmtTerm} {u : Bool} (h : Dec K t u)
    (hd : ∀ s T, t = .UConst s T → md.dl t ≠ []) : condVal md K t = some u := by
  cases t
  case UConst s T =>
    cases h with
    | mem hm =>
      have hk := known_of_mem_clash hcl hm
      have hne := hd s T rfl
      unfold condVal blkVal
      cases hdl : md.dl (.UConst s T) with
      | nil => exact absurd hdl hne
      | cons d ds => simp only [hk]
  all_goals
    have hr := red_of_dec_clash hcl h
    simp only [condVal, hr]

/-- **The check takes the branch of a conditional whose condition it decides.** -/
theorem pickTop_of_condVal {c x y : SmtTerm} {u : Bool} (h : condVal md K c = some u) :
    pickTop md K (.ite c x y) = pickTop md K (if u then x else y) := by
  cases u <;> simp [pickTop, h]

/-- **At a constant, the check reads its first definition**, with the conditionals that the literals decide taken
to their branch. -/
theorem pickConst_of_head {s : native_String} {T : SmtType} {d : SmtTerm} (h : (md.dl (.UConst s T)).head? = some d)
    (hs : valueSortB d = true) : pickConst md K (.UConst s T) = pickTop md K d := by
  unfold pickConst
  cases hdl : md.dl (.UConst s T) with
  | nil => rw [hdl] at h; cases h
  | cons d' ds =>
    rw [hdl] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [hs]

/-- **At a symbol whose printed meaning is a conditional on a condition that the literals decide, the check takes
its branch**: what `Picks.mean` and then `Picks.ite` do on the template. -/
theorem pickConst_mean_ite {w v : SmtTerm → SmtTerm} (hv : Homo v) {x m b1 ta ea : SmtTerm} {u : Bool}
    {s : native_String} {T : SmtType} (hw : w x = .UConst s T) (hdl : (md.dl (w x)).head? = some (v m))
    (hs : valueSortB (v m) = true) (hm : m = .ite b1 ta ea) (hc : condVal md K (v b1) = some u) :
    pickConst md K (w x) = pickTop md K (v (if u then ta else ea)) := by
  rw [hw] at hdl ⊢
  rw [pickConst_of_head hdl hs, hm, hv.ite, pickTop_of_condVal hc]
  cases u <;> rfl

end

end Sites

end Inox.Rules.Coverage.Gen
