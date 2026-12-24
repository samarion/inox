/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PropCodes
public import Inox.Joined.ExtFo
public import Inox.Joined.WitFns
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The kinds of function values compared by their classes

The link lowers the function values whose extensional equalities it compares to the values of
their codes in the query: the codes of their classes at the erasure of the type of their
dispatcher (`chainCodeT`). Where the program compares functions by their values, function values
of such kinds are extensionally equal exactly when their codes are (`relK_eq`, `relK_code_eq`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (mkClo fnParams LK)

variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}

/-- How the link relates the function values of the variables whose extensional equalities it
lowers to their values in the query: the value of the kind of their code, the code of their class
at the erasure of the type `Tk k` of the kind, a type of functions at which those of one class are
extensionally equal (`ExtIn`), and at which they are typed (`TCV`). At the types of `ExtT`, extensional
equality is the equality of classes. -/
def RelK (O : Oracle) (P : Program) (Tk : LK → Ty) (k : LK) (v v' : Value) : Prop :=
  v' = kindVal k (chainCodeT O P (erase (Tk k)) v) ∧ (∃ ps b e, v = .ClosureV ps b e) ∧
    ExtIn O P (erase (Tk k)) ∧ TCV O P (erase (Tk k)) v

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P)
include hO hTW hEC hE

theorem relK_eq [KeepsAdmitted O P] {Tk : LK → Ty} {k : LK} {v w v' w' : Value}
    (hT : ExtT O P (erase (Tk k)))
    (hv : RelK O P Tk k v v') (hw : RelK O P Tk k w w') (h : O.ext_equal P v w = true) :
    v' = w' := by
  obtain ⟨rfl, -, -, hiv⟩ := hv
  obtain ⟨rfl, -, -, hiw⟩ := hw
  rw [chainCodeT_eq ((ext_iff_csame hO hTW hEC hE hT hiv hiw).1 h)]

/-- Function values related by `RelK` at kinds of one type with the same codes are
extensionally equal. -/
theorem relK_ext_of_code [KeepsAdmitted O P] {Tk : LK → Ty} {k k' : LK} {v w v' w' : Value}
    (hv : RelK O P Tk k v v') (hw : RelK O P Tk k' w w') (hk : Tk k = Tk k')
    (h : chainCodeT O P (erase (Tk k)) v = chainCodeT O P (erase (Tk k')) w) :
    O.ext_equal P v w = true := by
  obtain ⟨-, -, hT, hiv⟩ := hv
  obtain ⟨-, -, -, hiw⟩ := hw
  rw [← hk] at hiw h
  refine ext_of_csame hO hTW hEC hE hT ?_
  rcases (chainCodeT_inv h).2 with rfl | hc
  · exact .step (cstep_self hiv)
  · exact hc

/-- Function values related by `RelK` at a common code kind are extensionally equal exactly when
their lowered integer codes are equal. -/
theorem relK_code_eq [KeepsAdmitted O P] {Tk : LK → Ty} {g : Id} {v w : Value} {i j : Int}
    (hT : ExtT O P (erase (Tk (.code g))))
    (hv : RelK O P Tk (.code g) v (.IntV i)) (hw : RelK O P Tk (.code g) w (.IntV j)) :
    O.ext_equal P v w = true ↔ i = j := by
  refine ⟨fun h => ?_, fun h => relK_ext_of_code hO hTW hEC hE hv hw rfl ?_⟩
  · have := relK_eq hO hTW hEC hE hT hv hw h
    simpa using this
  · have hi := hv.1
    have hj := hw.1
    simp only [kindVal, Value.IntV.injEq] at hi hj
    rw [← hi, ← hj, h]

end

/-- A function value related by `RelK` at a code kind is a closure whose lowered value is an
integer code. -/
theorem relK_code_closure {Tk : LK → Ty} {g : Id} {v v' : Value}
    (hv : RelK O P Tk (.code g) v v') :
    (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ j : Int, v' = .IntV j := by
  obtain ⟨rfl, hc, -⟩ := hv
  exact ⟨hc, _, rfl⟩

/-- A function value at the type of the dispatcher of a kind, a type of `extIn`, is related by
`RelK` to the value of the kind of its code. -/
theorem relK_of_funPlain (hO : O.Sound) {R : Inox.Joined.InputRead}
    [KeepsAdmitted O R.program] {L : Link}
    (hTW : O.TypingWF R.program) {k : LK} {T : Ty} {v : Value}
    (hk : kindTy R L k = T) (hT : extIn R.program (erase T) = true) (h : FunPlain O R T v) :
    RelK O R.program (kindTy R L) k v
      (kindVal k (chainCodeT O R.program (erase (kindTy R L k)) v)) := by
  subst hk
  exact ⟨rfl, funPlain_closure h, extIn_of hO hTW hT, h.2⟩


end Inox.Joined
