/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms
public import Inox.TypeOf
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Inox.TypeOf

@[expose] public section

/-!
# The types of the subterms of many terms, each computed once

`typeOf` reads a term from its leaves, and at each of them it reads the declaration of the datatype of
a constant. A check that asks for the types of many terms with common subterms does this again for each.
`TyTab` keeps the types of the terms that were asked for and of their subterms (`TyTab.fill`), and
`TyTab.typ` reads them.

`Shared.term` gives equal subterms and equal declarations of datatypes the same objects, so that the
comparisons, which look at the pointers first (`Inox.TermEq`), don't read them again. Nothing is proved
about it.
-/

namespace Inox.FastTerms

open Smtm SmtEval

/-- One step of `typeOf`, where `ty` gives the types of the subterms. -/
@[inline] def typeWith (ty : SmtTerm → SmtType) : SmtTerm → SmtType
  | .ite c a b => match ty c with
    | .Bool => let T := ty a; if teqB T (ty b) then T else .None
    | _ => .None
  | .not a => match ty a with
    | .Bool => .Bool
    | _ => .None
  | .or a b | .and a b | .imp a b => boolBoth (ty a) fun _ => ty b
  | .eq a b => match ty a with
    | .None => .None
    | T => if teqB T (ty b) then .Bool else .None
  | .plus a b | .neg a b | .mult a b => __smtx_typeof_arith_overload_op_2 (ty a) (ty b)
  | .lt a b | .leq a b | .gt a b | .geq a b => __smtx_typeof_arith_overload_op_2_ret (ty a) (ty b) .Bool
  | .uneg a => __smtx_typeof_arith_overload_op_1 (ty a)
  | .Apply (.DtSel s d i j) x => match ty x with
    | .Datatype s' d' =>
      if teqB (.Datatype s d) (.Datatype s' d') then
        let U := selTy s d i j
        if (if wfArg x then wfIn d U else wfB U) then U else .None
      else .None
    | _ => .None
  | .Apply (.DtTester s d i) x =>
    match ty x with
    | .Datatype s' d' => if teqB (.Datatype s d) (.Datatype s' d') then
        if hasCons (__smtx_dd_lookup s d) i then .Bool else .None
      else .None
    | _ => .None
  | .Apply f x => applyTy (ty f) fun _ => ty x
  | t => typeOf t

theorem typeWith_typeOf (t : SmtTerm) : typeWith typeOf t = typeOf t := by
  unfold typeWith
  split <;> try rfl
  simp [typeOf]

/-- Types of terms. -/
def TyTab := { m : @Std.HashMap SmtTerm SmtType smtBEq _ // ∀ t T, m[t]? = some T → typeOf t = T }

instance : EmptyCollection TyTab := ⟨⟨∅, by simp⟩⟩

/-- The type of `t`, from the table where it has it. -/
@[inline] def TyTab.typ (m : TyTab) (t : SmtTerm) : SmtType :=
  match m.1[t]? with
  | some T => T
  | none => typeOf t

theorem TyTab.typ_eq (m : TyTab) (t : SmtTerm) : m.typ t = typeOf t := by
  unfold TyTab.typ
  split
  · next h => exact (m.2 _ _ h).symm
  · rfl

theorem TyTab.typ_smt (m : TyTab) (t : SmtTerm) : m.typ t = __smtx_typeof t :=
  (m.typ_eq t).trans (typeOf_eq t).symm

/-- The table with the type of `t`, from those of its subterms. -/
@[inline] def TyTab.put (m : TyTab) (t : SmtTerm) : TyTab :=
  let T := typeWith m.typ t
  have hT : typeOf t = T := by
    show _ = typeWith m.typ t
    rw [show m.typ = typeOf from funext m.typ_eq, typeWith_typeOf]
  ⟨m.1.insert t T, fun u U h => by
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · next hu => rw [← (smtBEq_iff _ _).mp hu, hT]; exact Option.some.inj h
    · exact m.2 _ _ h⟩

/-- The table with the types of `t` and its subterms. -/
def TyTab.fill (m : TyTab) (t : SmtTerm) : TyTab :=
  if m.1.contains t then m else
  match t with
  | .ite c a b => (((m.fill c).fill a).fill b).put (.ite c a b)
  | .not a => (m.fill a).put (.not a)
  | .or a b => ((m.fill a).fill b).put (.or a b)
  | .and a b => ((m.fill a).fill b).put (.and a b)
  | .imp a b => ((m.fill a).fill b).put (.imp a b)
  | .eq a b => ((m.fill a).fill b).put (.eq a b)
  | .plus a b => ((m.fill a).fill b).put (.plus a b)
  | .neg a b => ((m.fill a).fill b).put (.neg a b)
  | .mult a b => ((m.fill a).fill b).put (.mult a b)
  | .lt a b => ((m.fill a).fill b).put (.lt a b)
  | .leq a b => ((m.fill a).fill b).put (.leq a b)
  | .gt a b => ((m.fill a).fill b).put (.gt a b)
  | .geq a b => ((m.fill a).fill b).put (.geq a b)
  | .uneg a => (m.fill a).put (.uneg a)
  | .Apply f x => ((m.fill f).fill x).put (.Apply f x)
  | t => m.put t

/-- The terms and the declarations met so far. -/
structure Shared where
  terms : @Std.HashMap SmtTerm SmtTerm smtBEq _ := ∅
  decls : Std.HashMap Nat (List SmtDatatypeDecl) := ∅

/-- The number of the datatypes of `d` and of the characters of their names, by which the declarations are
looked up. -/
def declKey : SmtDatatypeDecl → Nat → Nat
  | .nil, n => n
  | .cons s _ d, n => declKey d (s.foldl (fun n c => (31 * n + c) % 4294967291) (n + 1))

/-- The object for the declaration `d`. -/
def Shared.decl (S : Shared) (d : SmtDatatypeDecl) : Shared × SmtDatatypeDecl :=
  let k := declKey d 0
  let ds := S.decls.getD k []
  match ds.find? fun d' => d = d' with
  | some d' => (S, d')
  | none => ({ S with decls := S.decls.insert k (d :: ds) }, d)

/-- `T`, with the objects for its declarations. -/
def Shared.type (S : Shared) : SmtType → Shared × SmtType
  | .Datatype s d => let r := S.decl d; (r.1, .Datatype s r.2)
  | .FunType A B => let a := S.type A; let b := a.1.type B; (b.1, .FunType a.2 b.2)
  | .Map A B => let a := S.type A; let b := a.1.type B; (b.1, .Map a.2 b.2)
  | .Set A => let a := S.type A; (a.1, .Set a.2)
  | T => (S, T)

/-- The object for `t`, whose parts are shared. -/
@[inline] def Shared.node (S : Shared) (t : SmtTerm) : Shared × SmtTerm :=
  match S.terms[t]? with
  | some u => (S, u)
  | none => ({ S with terms := S.terms.insert t t }, t)

/-- The object for the leaf `t`, which `mk` makes with shared parts where it is new. -/
@[inline] def Shared.leaf (S : Shared) (t : SmtTerm) (mk : Shared → Shared × SmtTerm) : Shared × SmtTerm :=
  match S.terms[t]? with
  | some u => (S, u)
  | none => let r := mk S; ({ r.1 with terms := r.1.terms.insert r.2 r.2 }, r.2)

/-- `t`, with the same objects for equal subterms and declarations. -/
def Shared.term (S : Shared) (t : SmtTerm) : Shared × SmtTerm :=
  let two := fun (a b : Shared → Shared × SmtTerm) (mk : SmtTerm → SmtTerm → SmtTerm) =>
    let a := a S; let b := b a.1; b.1.node (mk a.2 b.2)
  match t with
  | .UConst s T => S.leaf t fun S => let r := S.type T; (r.1, .UConst s r.2)
  | .Var s T => S.leaf t fun S => let r := S.type T; (r.1, .Var s r.2)
  | .DtCons s d i => S.leaf t fun S => let r := S.decl d; (r.1, .DtCons s r.2 i)
  | .DtSel s d i j => S.leaf t fun S => let r := S.decl d; (r.1, .DtSel s r.2 i j)
  | .DtTester s d i => S.leaf t fun S => let r := S.decl d; (r.1, .DtTester s r.2 i)
  | .Apply f x => two (·.term f) (·.term x) .Apply
  | .eq a b => two (·.term a) (·.term b) .eq
  | .and a b => two (·.term a) (·.term b) .and
  | .or a b => two (·.term a) (·.term b) .or
  | .imp a b => two (·.term a) (·.term b) .imp
  | .plus a b => two (·.term a) (·.term b) .plus
  | .neg a b => two (·.term a) (·.term b) .neg
  | .mult a b => two (·.term a) (·.term b) .mult
  | .lt a b => two (·.term a) (·.term b) .lt
  | .leq a b => two (·.term a) (·.term b) .leq
  | .gt a b => two (·.term a) (·.term b) .gt
  | .geq a b => two (·.term a) (·.term b) .geq
  | .not a => let a := S.term a; a.1.node (.not a.2)
  | .uneg a => let a := S.term a; a.1.node (.uneg a.2)
  | .ite c a b =>
    let c := S.term c; let a := c.1.term a; let b := a.1.term b
    b.1.node (.ite c.2 a.2 b.2)
  | t => S.node t

end Inox.FastTerms
