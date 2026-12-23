/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Terms
import Inox.Input

/-!
# How the source expressions of a certificate read quotients

The source expressions of a certificate construct a value of a quotient by the constructor of its
sort, `(upair r)`. In the script, the constructor builds a value of the datatype, and the value of
the quotient is the class of it, `(absUPair (upair r))`, by the function that the certificate's table
of the symbols of the solver marks with `quotient-class`. `quotientRead` puts these calls in the
source expressions, the bodies of the functions and the meanings of the local symbols of the
instances, so that they mean the values that the input has.

A local symbol that stands for the representation that a value of a quotient is read as means the
value itself in its template. Where a value is built from a representation, the solver reads that
one, as the clause of the instance of the read says: `(=> b (= v r))`. The symbol is then defined as
`r` rather than as the class.

The proofs hold of any reading of the certificate, so that nothing relies on this one.
-/

namespace Inox

open Logos (Sexp)

/-- The constructors of the sorts of quotients, each with the function of the script that gives the
class of a construction, and the sorts, by the certificate's table of the symbols of the solver. -/
structure QuotientSyms where
  ctors : List (String × String) := []
  sorts : List Sexp := []

/-- The quotients of the table of the symbols of the solver. -/
def quotientSyms (certificate : Sexp) : QuotientSyms :=
  let rows := Input.sectionOf certificate "solver-symbols"
  let classes := rows.filterMap fun
    | .expr [.atom g, .atom "quotient-class", _, T] => some (T, g)
    | _ => none
  { ctors := rows.filterMap fun
      | .expr [.atom c, .atom "constructor", _, _, T] => (classes.lookup T).map (c, ·)
      | _ => none
    sorts := rows.filterMap fun
      | .expr [.atom s, .atom "sort", _, T] => (classes.lookup T).map fun _ => .atom s
      | _ => none }

/-- The function that gives the class of the constructions with the head `h`. -/
def QuotientSyms.classOf (Q : QuotientSyms) : Sexp → Option String
  | .atom c => Q.ctors.lookup c
  | .expr [.atom "as", .atom c, _] => Q.ctors.lookup c
  | _ => none

mutual
/-- `e` with the classes of the constructions of quotients in their place, but for those that a class
is already taken of (`inClass`). -/
def QuotientSyms.wrap (Q : QuotientSyms) (inClass : Bool) : Sexp → Sexp
  | .expr (h :: as) =>
    let e := .expr (h :: Q.wrapAll (match h with
      | .atom g => Q.ctors.any (·.2 == g)
      | _ => false) as)
    match Q.classOf h with
    | some g => if inClass || as.isEmpty then e else .expr [.atom g, e]
    | none => e
  | e => e
/-- `wrap` of each expression. -/
def QuotientSyms.wrapAll (Q : QuotientSyms) (inClass : Bool) : List Sexp → List Sexp
  | [] => []
  | e :: es => Q.wrap inClass e :: Q.wrapAll inClass es
end

/-- The representations that the local symbols of the sorts of quotients are read as, by the
instances whose only clause says so, where these say one. -/
def quotientReads (Q : QuotientSyms) (checked : Checked) : List (Sexp × Sexp) :=
  let vars := checked.script.filterMap fun
    | .expr [.atom "declare-fun", x, .expr [], T] | .expr [.atom "declare-const", x, T] =>
      if Q.sorts.contains T then some x else none
    | _ => none
  let reads := checked.applied.filterMap fun
    | ("Unfold", [.expr [.atom "=>", _, .expr [.atom "=", v, r]]]) =>
      if vars.contains v then some (v, r) else none
    | _ => none
  reads.filter fun (v, r) => reads.all fun (v', r') => v' != v || r' == r

/-- `checked` with the classes of the constructions of quotients in its source expressions, the
bodies of its functions and the meanings of its local symbols, and these of the representations that
values are read as defined as these. -/
def quotientReadWith (Q : QuotientSyms) (checked : Checked) : Checked :=
  if Q.ctors.isEmpty then checked else
  let reads := quotientReads Q checked
  { checked with
    expressions := Q.wrapAll false checked.expressions
    sources := Q.wrapAll false checked.sources
    lambdaSources := Q.wrapAll false checked.lambdaSources
    defined := checked.defined.map (·.map fun (v, m) => (v, (reads.lookup v).getD (Q.wrap false m))) }

/-- `quotientReadWith` of the quotients of the certificate. -/
def quotientRead (certificate : Sexp) (checked : Checked) : Checked :=
  quotientReadWith (quotientSyms certificate) checked

end Inox
