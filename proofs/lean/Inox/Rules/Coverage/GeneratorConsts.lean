/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorRuns
public import Inox.Rules.Coverage.GeneratorCone

@[expose] public section

/-! STUB: to be replaced by the module of "Prove the generator's constant results are fresh". -/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

def leafy (t : SmtTerm) : Bool :=
  match t with
  | .UConst _ _ => true
  | t => (letVarOf t).isSome

def andFlat (q : SmtTerm) : List SmtTerm :=
  match q with
  | .and _ _ => andParts q
  | q => [q]

def orFlat (q : SmtTerm) : List SmtTerm :=
  match q with
  | .or _ _ => orParts q
  | q => [q]

def isMarkCond : SmtTerm → Bool
  | .eq (.String _) (.String _) => true
  | _ => false

def mayConst : SmtTerm → Bool
  | .UConst _ _ => true
  | .ite (.xor _ (.Boolean false)) b _ => mayConst b
  | .ite (.xor c (.Boolean true)) b _ => isMarkCond c || mayConst b
  | .imp _ _ => true
  | .forall _ _ _ => true
  | .and x y => (andParts (.and x y)).any fun q => (andFlat q).any leafy
  | .or x y => (orParts (.or x y)).any fun q => (orFlat q).any leafy
  | _ => false

set_option warningAsError false in
theorem mayConst_replaceT {m bd b : SmtTerm} {s : native_String} {T : SmtType} {k : Nat}
    (hb : mayConst b = false) (hm : (letVarOf m).isSome = true) (hbd : bd = .UConst s T) :
    mayConst (replaceT m bd k b) = false := sorry

def ConstOut (o : Ops) (s : St) (r : SmtTerm × St) : Prop :=
  ∀ w T, r.1 = .UConst w T → ∃ j pfx U, s.next ≤ j ∧ j < r.2.next ∧ o.fresh j pfx U = .UConst w T

set_option warningAsError false in
theorem rec_constOut {o : Ops} (hfresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T)
    (hinj : ∀ n m p q T T', o.fresh n p T = o.fresh m q T' → n = m ∧ p = q)
    (hq : ∀ t, o.quotEq t = false) (hqa : ∀ t, o.quotArg t = none) (hcl : ∀ t, o.classOf t = none)
    (hinv : ∀ t, (o.partialFns && o.construction t && (o.guard t).isSome) = false) : ∀ n,
    (∀ p fs e pol s, mayConst e = false → ConstOut o s (rec o n p fs e pol s)) ∧
    (∀ p fs ms b pol s, mayConst b = false → ConstOut o s (recLets o n p fs ms b pol s)) := sorry

end Inox.Rules.Coverage.Gen
