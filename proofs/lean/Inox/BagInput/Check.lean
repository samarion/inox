/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input
import Inox.PredInput
import Inox.BagNames
import Inox.BagInput.Typed
import Inox.BagInput.Programs
import Inox.EncTypes

/-!
# The input with bags and its encoding: the check

The input of a certificate may have bags, which the encoder of bags replaces by values of its
datatype before the solver sees them. `Inox.Joined.readInput` reads the input `R0` with its bags
and, of `Inox.Joined.encodedInput`, the encoded input `Re`, which is the one that the link lowers
to the query of Logos. `check` decides that a solution of `R0` gives one of `Re`
(`Inox.BagInput.solution_encoded`, in `Sound.lean`), so that where `Re` has no solution, neither
has `R0`:

* `Re` defines the encoder's datatypes and its functions as the encoder does (`bagsCheck`), with
  the names that its function `treeGet` gives, among the definitions that the witness of the
  certificate gives for the encoder of bags (`encoderSymbols`, `linkOf`);
* the constraints of `R0` and of `Re` are those that `covers_encoded` covers, with these names;
* both define the constructors, the sorts and the functions of its signature as the coverage reads
  them, `R0` with their bodies in the input and `Re` with their encoded bodies (`programsCheck`, in
  `Programs.lean`), and it has no uninterpreted functions, of which the theorems take any
  interpretation;
* the types of the elements of bags are types of elements (`elemsOk`), such as sets, tuples and
  bags;
* the sorts that quantifiers range over and whose fields hold bags are defined in both, in `Re` as the
  encoding of those of `R0` (`rangesCheck`);
* the variables of `R0` and `Re` are the same, of types that quantifiers of the encoding theorem
  may range over (`paramKindCheck`), which are of `closedOk` in `Re` (`varsOk`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.Lowered

deriving instance DecidableEq for Inox.Bags.Names

/-- The names of the encoder of bags in a program, with those of its invariant `inv` and of its
parameter `bi`, and those of its equality `eq` and of its parameters `b1` and `b2`. -/
structure BagLink where
  N : Inox.Bags.Names
  inv : Id
  bi : Id
  eq : Id
  b1 : Id
  b2 : Id

/-- The identifiers of the definitions that the encoder `name` adds, of the symbols that the
witness of the certificate gives for them in its block `encoders`, as the symbols of the sources
name them. -/
def encoderSymbols (certificate : Logos.Sexp) (name : String) : List Id :=
  let t := Table.of (sectionOf certificate "source-symbols")
  (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "encoders" :: rows) => rows.flatMap fun
      | .expr (.atom n :: syms) =>
        if n == name then syms.filterMap fun | .atom a => some (t.id a) | _ => none else []
      | _ => []
    | _ => []

/-- The names of the encoder of bags in the encoded input: those that `namesOfGet` reads of the
first of the definitions `syms` of the encoder that is its function `get`, and those of the
invariant and the equality of its datatype. -/
def linkOf (syms : List Id) (Re : InputRead) : Option BagLink :=
  match syms.findSome? (namesOfGet Re.funs Re.ctors) with
  | some N => match lookup_sort Re.sorts N.bag, lookup_sort Re.sorts N.wbag with
    | .Ok (.Sort _ _ (some inv) _), .Ok (.Sort _ _ _ (some eq)) =>
      match lookup_fun Re.funs inv, lookup_fun Re.funs eq with
      | .Ok (.FunDef _ _ [bi] _ _ _), .Ok (.FunDef _ _ [b1, b2] _ _ _) => some ⟨N, inv, bi, eq, b1, b2⟩
      | _, _ => none
    | _, _ => none
  | none => none

/-- The coverage without the predicates of refined types. -/
def _root_.Inox.Input.Coverage.plain (C : Coverage) : Coverage := { C with sig := C.sig.noPreds }

/-- What the encoding theorem assumes of the elements `i` of bags (`Inox.Encoded.base_exists`):
their type has no refinements and doesn't mention the datatype of the encoder, their values have no
functions, nor bags where the signature says so, and they are of the kind of their type where
quantifiers range over them. -/
def elemOk (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (F : List (Id × List Ty × Kind))
    (i : Nat) : Bool :=
  let k := elemKindAt S i
  (match S.sig.elemKind i with | .elem j => j == i | _ => true) &&
    tyEq (erase (T0 i)) (T0 i) && noBag N (T0 i) && foKind (foOf S) k &&
    (!S.sig.flatElem i || nbKind S.sig.flatElem (nbOf S) k) &&
    (!S.sig.quant i || (elemOfCheck N S T0 F 1000 (T0 i) k &&
      ((match S.sig.elemKind i with | .elem _ => false | _ => true) || inhKind k)))

/-- Each element of the bags of the coverage is of one type, of `elemOk`. -/
def elemsOk (C : Coverage) : Bool :=
  C.elems.all (fun (i, T) => decide (i < C.sig.elems.length) && tyEq (elemTy C.elems i) T) &&
    (List.range C.sig.elems.length).all fun i => elemOk C.names C.sig (elemTy C.elems) C.ranges i

/-- Whether the field `p` of a constructor of a sort of the type parameters `tparams`, at the type
arguments `Us`, holds no function values, or is of a type of functions without refinements, which is
at these arguments, without refinements, of a type of `recOk`. -/
def fnFieldOk (cs : List Constructor) (ss : List ADTSort) (tparams : List Id) (Us : List Ty) :
    Param → Bool
  | .Param _ T0 => !isArrow T0 || ((match T0 with | .FunctionType _ _ => true | _ => false) &&
      tyEq (erase T0) T0 && tysEq (erase_all Us) Us && tparams.length == Us.length &&
      tyEq (erase (esubst (fun x => (tparams.zip (erase_all Us)).lookup x) T0))
        (esubst (fun x => (tparams.zip (erase_all Us)).lookup x) T0) &&
      recOk cs ss (esubst (fun x => (tparams.zip (erase_all Us)).lookup x) T0))

/-- The fields of the constructors of the sort of a type of a datatype are of `fnFieldOk`. -/
def fnFieldsOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .ADTType s Us => match lookup_sort ss s with
    | .Ok (.Sort _ tparams _ _) => cs.all fun
      | .Constructor _ s' fs => s' != s || fs.all (fnFieldOk cs ss tparams Us)
    | _ => true
  | _ => true

/-- A variable of the type `T` in the input with bags and `U` in the encoded input is of the
kind `k`, and the types of its values in the encoded input are those of `OfTy`, or it is of a type
of functions, or of a type of `fnClosedOk` that may hold functions, whose values correspond
(`fnsCheck`). The function values of the fields of its values are of `fnFieldsOk`. -/
def varOk (C : Coverage) (cs : List Constructor) (ss : List ADTSort) (T U : Ty) (k : Kind) : Bool :=
  fnFieldsOk cs ss U &&
  ((closedOk ss true U && match paramKindCheck C.names C.sig C.elems T U with
    | some k' => kindEq k' k
    | none => false) ||
  ((isFnTy U || fnClosedOk ss U) && tyEq (erase U) U && C.sig.fns.any fun (Te, k', t, t') =>
    tyEq t T && tyEq t' U && kindEq k' k && Te.all fun p => C.elems.any fun q =>
      q.1 == p.1 && tyEq q.2 p.2))

/-- The variables of the two inputs and of the coverage are the same, one by one (`varOk`). -/
def varsOk (C : Coverage) (cs : List Constructor) (ss : List ADTSort) :
    List (Id × Ty) → List (Id × Ty) → List (Id × Kind) → Bool
  | [], [], [] => true
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc =>
    x == y && x == z && varOk C cs ss T U k && varsOk C cs ss r0 re rc
  | _, _, _ => false

/-- The constraints of the two inputs are those of the coverage, one by one. -/
def queriesOk : List Expr → List Expr → List (Expr × Expr) → Bool
  | [], [], [] => true
  | q :: r0, q' :: re, p :: rc =>
    Inox.Lowered.exprEq 1000 p.1 q && Inox.Lowered.exprEq 1000 p.2 q' && queriesOk r0 re rc
  | _, _, _ => false

/-- The uninterpreted functions of the encoded input: that of the encoder of merges of maps, if any. -/
def unintsOk (S : CSig) (Re : InputRead) : Bool :=
  Re.unintTys.all fun u => match S.merge with
    | some (_, g) => u.1 == g
    | none => false

/-- The checks of `check` for the names `L` of the encoder and the coverage `C`. -/
def coverCheck (L : BagLink) (C : Coverage) (R0 Re : InputRead) : Bool :=
  decide (C.names = L.N) && bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program &&
    programsCheck C.plain (elemTy C.elems) R0 Re && elemsOk C.plain &&
    rangesCheck L.N C.sig.noPreds C.refs (elemTy C.elems) C.ranges R0.program Re.program &&
    ctorsTyOk Re.ctors Re.sorts &&
    (C.sig.cmpArgs.isEmpty || R0.extEq == Re.extEq) &&
    (C.sig.fns.isEmpty || (R0.total == Re.total && R0.ctors.length != Re.ctors.length)) &&
    R0.funTys.isEmpty && Re.funTys.isEmpty &&
    unintsOk C.plain.sig Re && varsOk C Re.ctors Re.sorts R0.vars Re.vars C.vars &&
    queriesOk R0.query Re.query C.covered

/-- A solution of the input `R0` of the certificate, with its bags, gives one of the encoded
input `Re` (`Inox.BagInput.solution_encoded`). -/
def check (certificate : Logos.Sexp) (R0 Re : InputRead) : Bool :=
  match linkOf (encoderSymbols certificate "bags") Re with
  | some L =>
    let C := coversRead (Inox.Input.readInput certificate (some L.N))
    C.sig.fns.isEmpty && C.sig.unint.isEmpty && coverCheck L C R0 Re
  | none => false

/-- The interpretations of the encoded input that the solution of `check` is of (`mergeInterps`). -/
def encodedInterps (certificate : Logos.Sexp) (Re : InputRead) : List Interpretation :=
  match linkOf (encoderSymbols certificate "bags") Re with
  | some L => mergeInterps (coversRead (Inox.Input.readInput certificate (some L.N))).plain.sig Re
  | none => []

/-- `check` doesn't read the interpretations of the encoded input. -/
theorem check_interps' (certificate : Logos.Sexp) (R0 Re : InputRead) (is : List Interpretation) :
    check certificate R0 { Re with interps := is } = check certificate R0 Re := by
  have h : ∀ {N S refs T0 F P}, rangesCheck N S refs T0 F P ({ Re with interps := is } : InputRead).program =
      rangesCheck N S refs T0 F P Re.program := rangesCheck_same'
  have hb : ∀ {N inv bi eq b1 b2}, bagsCheck N inv bi eq b1 b2 ({ Re with interps := is } : InputRead).program =
      bagsCheck N inv bi eq b1 b2 Re.program := rfl
  have h' : ∀ C T0, programsCheck C T0 R0 { Re with interps := is } = programsCheck C T0 R0 Re :=
    fun _ _ => rfl
  simp only [check, coverCheck, h, hb, h']
  rfl

theorem encodedInterps_interps (certificate : Logos.Sexp) (Re : InputRead) (is : List Interpretation) :
    encodedInterps certificate { Re with interps := is } = encodedInterps certificate Re := rfl

/-- `check` doesn't read the interpretations of the input. -/
theorem check_interps (certificate : Logos.Sexp) (R0 Re : InputRead) (is : List Interpretation) :
    check certificate { R0 with interps := is } Re = check certificate R0 Re := by
  have h : ∀ {N S refs T0 F P}, rangesCheck N S refs T0 F ({ R0 with interps := is } : InputRead).program P =
      rangesCheck N S refs T0 F R0.program P := rangesCheck_same
  have h' : ∀ C T0, programsCheck C T0 { R0 with interps := is } Re = programsCheck C T0 R0 Re :=
    fun _ _ => rfl
  simp only [check, coverCheck, h, h']

end Inox.BagInput
