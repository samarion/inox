#!/usr/bin/env python3
# Copyright 2009-2026 EPFL, Lausanne
"""Small inputs for each pair of an operation of Inox and a type, and what the checker makes of them.

The operations and the types are those of Inox's trees: `check_listing` reads the classes of
`Expressions.scala` and `Types.scala` and fails when one is neither generated nor excluded here with a
reason. What a script has is not taken from this file but read back with `Pairs.scala`, which walks
the trees that Inox's parser builds; so is what a corpus of inputs covers.

Run from the root of the repository, with cvc5 on the PATH:

    sbt 'set Compile / unmanagedSourceDirectories += baseDirectory.value / "proofs/lean/features"' compile script
    proofs/lean/features/features.py generate OUT            # OUT/scripts, one script for each pair
    proofs/lean/features/features.py missing OUT FILE...     # the pairs that FILE... don't have
    proofs/lean/features/features.py run OUT CHECKER [-j N]  # Inox, then CHECKER, on the missing pairs
    proofs/lean/features/features.py table OUT               # OUT/table.tsv and OUT/table.md

A script asserts `(g t)` or `c`, and then neither, for an observer `g` that nothing else is known
about and a term `t` of the pair: it has no solution whatever `t` is, so `sat` is a wrong answer of
Inox, and a certificate of it has to encode `t`.
"""
import argparse
import re
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
AST = ROOT / "src" / "main" / "scala" / "inox" / "ast"


class Ty:
    """A type: its SMT-LIB syntax, its shape (as `Pairs.scala` writes it) and its head."""

    def __init__(self, smt, head, shape=None, kind="base", args=()):
        self.smt, self.head, self.shape, self.kind, self.args = smt, head, shape or head, kind, args

    def has_function(self):
        return self.kind in ("fnd", "fnc", "pid", "pic") or any(a.has_function() for a in self.args)


BASE = [
    Ty("Int", "Int"), Ty("Bool", "Bool"), Ty("UnitTuple", "Unit"), Ty("Char", "Char"),
    Ty("Real", "Real"), Ty("String", "String"), Ty("(_ BitVec 8)", "BVs"),
    Ty("(! (_ BitVec 8) :unsigned)", "BVu"), Ty("(_ FloatingPoint 8 24)", "FP"),
    Ty("RoundingMode", "RM"), Ty("A", "Param"),
]
INT = BASE[0]


def wrap(kind, t):
    a, s, h = t.smt, t.head, {"args": (t,)}
    table = {
        "tuple": (f"(Tuple {a} Int)", "Tuple", f"Tuple[{s},Int]"),
        "set": (f"(Set {a})", "Set", f"Set[{s}]"),
        "bag": (f"(Bag {a})", "Bag", f"Bag[{s}]"),
        "mapk": (f"(Array {a} Int)", "Map", f"Map[{s},Int]"),
        "mapv": (f"(Array Int {a})", "Map", f"Map[Int,{s}]"),
        "adt": (f"(Opt {a})", "ADT", f"ADT[{s}]"),
        "fnd": (f"(-> {a} Int)", "Fn", f"Fn[{s}->Int]"),
        "fnc": (f"(-> Int {a})", "Fn", f"Fn[Int->{s}]"),
        "ref": (f"(! {a} :var r :restrict (b r))", "Ref", f"Ref[{s}]"),
        "sig": (f"(Tuple (! {a} :var k) (! Int :var m :restrict (> m 0)))", "Sigma", f"Sigma[{s},Ref]"),
        "pid": (f"(-> (! {a} :var k :restrict (b k)) Int)", "Pi", f"Pi[Ref->Int]"),
        "pic": (f"(-> (! Int :var k) (! {a} :var m :restrict (b m)))", "Pi", f"Pi[Int->Ref]"),
    }
    smt, head, shape = table[kind]
    ty = Ty(smt, head, shape, kind, (t,))
    return ty


KINDS = ["tuple", "set", "bag", "mapk", "mapv", "adt", "fnd", "fnc", "ref", "sig", "pid", "pic"]
FUNCTION = wrap("fnd", INT)
SET = wrap("set", INT)
TYPES = list({t.smt: t for t in BASE + [wrap(k, t) for k in KINDS for t in BASE + [FUNCTION, SET]]}.values())


class Cell:
    def __init__(self, op, ty, term, result, decls=(), shape=None, asserts=None):
        self.op, self.ty, self.term, self.result, self.decls = op, ty, term, result, list(decls)
        self.shape, self.asserts = shape or ty.shape, asserts


def generic(t):
    """The operations that any type has."""
    a, R = "a", t.smt
    yield Cell("Variable", t, a, R)
    yield Cell("Let", t, f"(let ((z {a})) z)", R)
    yield Cell("IfExpr", t, "(ite d a a2)", R)
    yield Cell("Assume", t, "(assume d a)", R)
    yield Cell("Error", t, f'(ite d a (error {R} "no value"))', R)
    yield Cell("Equals", t, "(= a a2)", "Bool")
    yield Cell("FunctionInvocation", t, "(same a)", R, [f"(define-fun same ((x {R})) {R} x)"])
    yield Cell("UninterpretedCall", t, "(h a)", R, [f"(declare-fun h ({R}) {R})"])
    yield Cell("Forall", t, "a", R, asserts=[f"(assert (forall ((x {R})) (g x)))", "(assert (not (g a)))"])


LITERALS = {
    "Int": ("IntegerLiteral", "7"), "Bool": ("BooleanLiteral", "true"), "Unit": ("UnitLiteral", "tuple.unit"),
    "Char": ("CharLiteral", "(! #x0041 :char)"), "Real": ("FractionLiteral", "0.5"),
    "String": ("StringLiteral", '"ab"'), "BVs": ("BVLiteral", "#x07"),
    "BVu": ("BVLiteral", "(! #x07 :unsigned)"),
    "FP": ("FPLiteral", "(fp #b0 #x7f #b00000000000000000000000)"),
}


def family(t):
    """The operations of the particular types."""
    R = t.smt

    def cell(op, term, result=R, decls=(), shape=None):
        return Cell(op, t, term, result, decls, shape)

    if t.kind == "base" and t.head in LITERALS:
        op, lit = LITERALS[t.head]
        yield cell(op, lit)
    h = t.head
    if t.kind == "base" and h == "Bool":
        yield cell("Not", "(not a)")
        for op, s in [("And", "and"), ("Or", "or"), ("Implies", "=>")]:
            yield cell(op, f"({s} a a2)")
    if h in ("Int", "Real") and t.kind == "base":
        for op, s in [("Plus", "+"), ("Minus", "-"), ("Times", "*")]:
            yield cell(op, f"({s} a a2)")
        yield cell("UMinus", "(- a)")
        yield cell("Division", "(div a a2)" if h == "Int" else "(/ a a2)")
    if h == "Int" and t.kind == "base":
        yield cell("Modulo", "(mod a a2)")
        yield cell("Remainder", "(rem a a2)")
    if h in ("Int", "Real", "Char") and t.kind == "base":
        for op, s in [("LessThan", "<"), ("GreaterThan", ">"), ("LessEquals", "<="), ("GreaterEquals", ">=")]:
            yield cell(op, f"({s} a a2)", "Bool")
    if h in ("BVs", "BVu") and t.kind == "base":
        s = "s" if h == "BVs" else "u"
        signed = (lambda e: e) if h == "BVs" else (lambda e: f"(! {e} :unsigned)")
        for op, f in [("Plus", "bvadd"), ("Minus", "bvsub"), ("Times", "bvmul"), ("Division", f"bv{s}div"),
                      ("Remainder", f"bv{s}rem"), ("BVAnd", "bvand"), ("BVOr", "bvor"), ("BVXor", "bvxor"),
                      ("BVShiftLeft", "bvshl"), ("BVAShiftRight", "bvashr"), ("BVLShiftRight", "bvlshr")]:
            yield cell(op, f"({f} a a2)")
        if h == "BVs":
            yield cell("Modulo", "(bvsmod a a2)")
        yield cell("UMinus", "(bvneg a)")
        yield cell("BVNot", "(bvnot a)")
        for op, f in [("LessThan", "lt"), ("GreaterThan", "gt"), ("LessEquals", "le"), ("GreaterEquals", "ge")]:
            yield cell(op, f"(bv{s}{f} a a2)", "Bool")
        narrow = "(_ BitVec 4)" if h == "BVs" else "(! (_ BitVec 4) :unsigned)"
        wide = "(_ BitVec 16)" if h == "BVs" else "(! (_ BitVec 16) :unsigned)"
        yield cell("BVNarrowingCast", "((_ extract 3 0) a)", narrow)
        yield cell("BVWideningCast", f"((_ {'sign' if h == 'BVs' else 'zero'}_extend 8) a)", wide)
        yield cell("BVToInt", "(bv2nat a)", "Int")
        if h == "BVs":
            yield cell("BVSignedToUnsigned", "(! a :unsigned)", "(! (_ BitVec 8) :unsigned)")
        else:
            yield cell("BVUnsignedToSigned", "(! a :signed)", "(_ BitVec 8)")
        yield Cell("IntToBV", t, signed("((_ int2bv 8) n)"), R, ["(declare-const n Int)"])
        yield Cell("FPCast", t, f"((_ {'to_fp' if h == 'BVs' else 'to_fp_unsigned'} 8 24) RNE a)",
                   "(_ FloatingPoint 8 24)")
    if t.kind == "base" and h == "Real":
        yield cell("FPCast", "((_ to_fp 8 24) RNE a)", "(_ FloatingPoint 8 24)")
    if t.kind == "base" and h == "String":
        yield cell("StringConcat", "(str.++ a a2)")
        yield cell("SubString", "(str.substr a 0 1)")
        yield cell("StringLength", "(str.len a)", "Int")
    if t.kind == "base" and h == "RM":
        for op, s in [("RoundNearestTiesToEven", "RNE"), ("RoundNearestTiesToAway", "RNA"),
                      ("RoundTowardPositive", "RTP"), ("RoundTowardNegative", "RTN"),
                      ("RoundTowardZero", "RTZ")]:
            yield cell(op, s)
    if t.kind == "base" and h == "FP":
        rm = ["(declare-const m RoundingMode)"]
        for op, s in [("FPAdd", "fp.add m a a2"), ("FPSub", "fp.sub m a a2"), ("FPMul", "fp.mul m a a2"),
                      ("FPDiv", "fp.div m a a2"), ("FPFMA", "fp.fma m a a2 a"), ("Sqrt", "fp.sqrt m a"),
                      ("FPRound", "fp.roundToIntegral m a"), ("FPCast", "(_ to_fp 8 24) m a")]:
            yield cell(op, f"({s})", R, rm)
        for op, s in [("FPUMinus", "fp.neg a"), ("FPAbs", "fp.abs a"), ("FPMax", "fp.max a a2"),
                      ("FPMin", "fp.min a a2")]:
            yield cell(op, f"({s})")
        for op, s in [("FPEquals", "fp.eq a a2"), ("FPLessThan", "fp.lt a a2"), ("FPGreaterThan", "fp.gt a a2"),
                      ("FPLessEquals", "fp.leq a a2"), ("FPGreaterEquals", "fp.geq a a2"),
                      ("FPIsZero", "fp.isZero a"), ("FPIsInfinite", "fp.isInfinite a"), ("FPIsNaN", "fp.isNaN a"),
                      ("FPIsNegative", "fp.isNegative a"), ("FPIsPositive", "fp.isPositive a"),
                      ("FPIsNormal", "fp.isNormal a"), ("FPIsSubnormal", "fp.isSubnormal a")]:
            yield cell(op, f"({s})", "Bool")
        yield cell("FPToReal", "(fp.to_real a)", "Real")
        yield cell("FPToBV", "((_ fp.to_sbv 8) m a)", "(_ BitVec 8)", rm)
    if t.kind == "base" and h == "BVs":
        yield Cell("FPFromBinary", t, "((_ to_fp 8 24) ((_ sign_extend 24) a))", "(_ FloatingPoint 8 24)")

    if t.kind in ("tuple", "sig"):
        first = t.args[0].smt
        if t.kind == "tuple":
            yield cell("Tuple", "(tuple v 1)", R, [f"(declare-const v {first})"])
        yield cell("TupleSelect", "((_ tuple.select 0) a)", first)
    if t.kind in ("set", "bag"):
        e, E = t.args[0], t.args[0].smt
        v = [f"(declare-const v {E})"]
        if t.kind == "set":
            yield cell("FiniteSet", "(singleton v)", R, v)
            yield cell("SetAdd", "(insert a v)", R, v)
            yield cell("ElementOfSet", "(member v a)", "Bool", v)
            yield cell("SubsetOf", "(subset a a2)", "Bool")
            for op, s in [("SetUnion", "union"), ("SetIntersection", "intersection"), ("SetDifference", "setminus")]:
                yield cell(op, f"({s} a a2)")
        else:
            yield cell("FiniteBag", "(bag.singleton v 2)", R, v)
            yield cell("BagAdd", "(bag.insert a v)", R, v)
            yield cell("MultiplicityInBag", "(bag.multiplicity v a)", "Int", v)
            for op, s in [("BagUnion", "bag.union"), ("BagIntersection", "bag.intersection"),
                          ("BagDifference", "bag.difference")]:
                yield cell(op, f"({s} a a2)")
    if t.kind in ("mapk", "mapv"):
        K, V = (t.args[0].smt, "Int") if t.kind == "mapk" else ("Int", t.args[0].smt)
        kv = [f"(declare-const k {K})", f"(declare-const v {V})"]
        yield cell("FiniteMap", f"((as const {R}) v)", R, kv)
        yield cell("MapApply", "(select a k)", V, kv)
        yield cell("MapUpdated", "(store a k v)", R, kv)
        yield cell("MapMerge", "(map.merge s a a2)", R, [f"(declare-const s (Set {K}))"])
    if t.kind == "adt":
        E = t.args[0].smt
        v = [f"(declare-const v {E})"]
        yield cell("ADT", "(some v)", R, v)
        yield cell("IsConstructor", "((_ is some) a)", "Bool")
        yield cell("ADTSelector", "(val a)", E)
    if t.kind in ("fnd", "pid"):
        D = t.args[0].smt
        yield cell("Application", "(a v)", "Int", [f"(declare-const v {D})"])
        yield cell("Lambda", f"(lambda ((x {D})) 1)", f"(-> {D} Int)",
                   shape=f"Fn[{t.args[0].shape.split('[')[0]}->Int]")
    if t.kind in ("fnc", "pic"):
        C = t.args[0].smt
        yield cell("Application", "(a v)", C, ["(declare-const v Int)"])
        yield cell("Lambda", "(lambda ((x Int)) v)", f"(-> Int {C})", [f"(declare-const v {C})"],
                   shape=f"Fn[Int->{t.args[0].head}]")


def propositions():
    """The connectives over propositions that are quantified, which Inox keeps apart."""
    p, q = "(forall ((x Int)) (g x))", "(forall ((y Int)) (k y))"
    t = Ty("Bool", "Bool")
    for op, term in [("Not", f"(not {p})"), ("And", f"(and {p} {q})"), ("Or", f"(or {p} {q})"),
                     ("Implies", f"(=> {p} {q})"), ("Equals", f"(= {p} {q})"), ("IfExpr", f"(ite d {p} {q})"),
                     ("Assume", f"(assume d {p})"), ("Let", f"(let ((z {p})) z)")]:
        yield Cell(op, t, term, "Bool", ["(declare-fun k (Int) Bool)"], shape="quantified",
                   asserts=[f"(assert (or c {term}))", "(assert (not c))", f"(assert (not {term}))"])


def modes(cell):
    if cell.ty.has_function():
        return ["none", "intensional", "extensional"]
    return ["none"]


def script(cell, mode):
    t = cell.ty
    text = " ".join([t.smt, cell.term, cell.result] + cell.decls + (cell.asserts or []))
    lines = [f"; {cell.op} at {cell.shape}", f"(set-option :function-equality {mode})"]
    if "(Opt " in text or "some" in text:
        lines.append("(declare-datatypes ((Opt 1)) ((par (X) ((none) (some (val X))))))")
    if re.search(r"\bA\b", text):
        lines.append("(declare-sort A 0)")
    if "(b " in text:
        base = t.args[0].smt
        lines.append(f"(declare-fun b ({base}) Bool)")
    needs = lambda v: re.search(rf"(?<![\w.\-]){v}(?![\w.\-])", " ".join([cell.term] + (cell.asserts or [])))
    for v in ("a", "a2"):
        if needs(v):
            lines.append(f"(declare-const {v} {t.smt})")
    lines += ["(declare-const c Bool)"]
    if needs("d"):
        lines.append("(declare-const d Bool)")
    lines += cell.decls
    observed = t.smt if cell.asserts and cell.op == "Forall" else cell.result
    lines.append(f"(declare-fun g ({'Int' if cell.shape == 'quantified' else observed}) Bool)")
    lines += cell.asserts or [f"(assert (or c (g {cell.term})))", "(assert (not c))",
                              f"(assert (not (g {cell.term})))"]
    lines += ["(check-sat)", "(get-proof)", ""]
    return "\n".join(lines)


def cells():
    for t in TYPES:
        yield from generic(t)
        yield from family(t)
    yield from propositions()


def slug(text):
    return re.sub(r"[^A-Za-z0-9]+", "-", text).strip("-")


def index(out):
    rows = [line.split("\t") for line in (out / "index.tsv").read_text().splitlines()]
    return {name: (op, shape, mode) for name, op, shape, mode in rows}


# The classes of the trees that no script is for, and why
EXCLUDED_EXPRS = {
    "GenericValue": "a value of a type parameter in a model, which no input can write",
}
EXCLUDED_TYPES = {
    "Untyped": "the type of an ill-typed tree",
    "PropType": "no syntax of SMT-LIB: the connectives over quantifiers stand for it",
}
TYPE_HEADS = {
    "BooleanType": "Bool", "UnitType": "Unit", "CharType": "Char", "IntegerType": "Int", "RealType": "Real",
    "StringType": "String", "BVType": "BVs", "FPType": "FP", "RoundingMode": "RM", "TypeParameter": "Param",
    "TupleType": "Tuple", "SetType": "Set", "BagType": "Bag", "MapType": "Map", "FunctionType": "Fn",
    "ADTType": "ADT", "PiType": "Pi", "SigmaType": "Sigma", "RefinementType": "Ref",
}


def check_listing():
    exprs = (AST / "Expressions.scala").read_text()
    names = re.findall(r"^  (?:sealed )?case class (\w+)[^\n]*?\b", exprs, re.M)
    names += re.findall(r"^  object (\w+) extends Expr\b", exprs, re.M)
    types = (AST / "Types.scala").read_text()
    kinds = re.findall(r"^  (?:sealed )?case (?:class|object) (\w+)", types, re.M)
    kinds += re.findall(r"^  object (\w+) extends Type\b", types, re.M)
    ops = {c.op for c in cells()}
    heads = {t.head for t in TYPES}
    errors = [f"operation {n} has no script" for n in names if n not in ops and n not in EXCLUDED_EXPRS]
    errors += [f"type {k} has no script" for k in kinds
               if k not in EXCLUDED_TYPES and TYPE_HEADS.get(k) not in heads]
    if errors:
        sys.exit("\n".join(errors))
    print(f"{len(names)} classes of expressions and {len(kinds)} of types, all generated or excluded")


def generate(out):
    check_listing()
    (out / "scripts").mkdir(parents=True, exist_ok=True)
    rows = []
    for cell in cells():
        for mode in modes(cell):
            name = f"{slug(cell.op)}__{slug(cell.shape)}__{slug(cell.ty.smt)[:60]}__{mode}"
            (out / "scripts" / f"{name}.smt3").write_text(script(cell, mode))
            rows.append(f"{name}\t{cell.op}\t{cell.shape}\t{mode}")
    assert len(rows) == len({r.split("\t")[0] for r in rows}), "two scripts of one name"
    (out / "index.tsv").write_text("\n".join(rows) + "\n")
    print(f"{len(rows)} scripts")


def classpath():
    text = (ROOT / "inox").read_text()
    return re.search(r"^SCALACLASSPATH=(.*)$", text, re.M).group(1).strip('"')


def pairs_of(files):
    """(file -> {(operation, shape)}, file -> error), from `Pairs.scala`."""
    found, errors = defaultdict(set), {}
    files = [str(f) for f in files]
    for i in range(0, len(files), 500):
        res = subprocess.run(["java", "-cp", classpath(), "Pairs"] + files[i:i + 500],
                             capture_output=True, text=True, check=True)
        for line in res.stdout.splitlines():
            parts = line.split("\t")
            if len(parts) == 3 and parts[1] == "ERROR":
                errors[parts[0]] = parts[2]
            elif len(parts) == 3:
                found[parts[0]].add((parts[1], parts[2]))
    return found, errors


def missing(out, corpus):
    covered_by, errors = pairs_of(corpus)
    if errors:
        sys.exit(f"the corpus has files that don't parse: {errors}")
    covered = set().union(*covered_by.values())
    (out / "covered.tsv").write_text("".join(f"{op}\t{sh}\n" for op, sh in sorted(covered)))
    rows = index(out)
    paths = [out / "scripts" / f"{n}.smt3" for n in rows]
    found, errors = pairs_of(paths)
    todo, status = [], []
    for name, (op, shape, mode) in rows.items():
        path = str(out / "scripts" / f"{name}.smt3")
        wanted = (op, "Bool" if shape == "quantified" else shape)
        if path in errors:
            status.append(f"{name}\trejected by the parser\t{errors[path]}")
        elif wanted not in found[path]:
            status.append(f"{name}\tnot the pair\tInox reads it as other operations or types")
        elif shape != "quantified" and wanted in covered:
            status.append(f"{name}\tcovered\t")
        else:
            todo.append(name)
    (out / "todo").write_text("".join(n + "\n" for n in todo))
    (out / "status.tsv").write_text("".join(s + "\n" for s in status))
    print(f"{len(corpus)} files have {len(covered)} pairs; of {len(rows)} scripts, "
          f"{dict(Counter(s.split(chr(9))[1] for s in status))}, {len(todo)} to run")


def run(out, checker, jobs):
    (out / "ans").mkdir(exist_ok=True)
    (out / "res").mkdir(exist_ok=True)

    def one(name):
        answer, result = out / "ans" / f"{name}.txt", out / "res" / f"{name}.out"
        if not answer.exists():
            cmd = [str(ROOT / "inox"), "--solvers=smt-cvc5", "--timeout=30", "--model-format=smtlib",
                   "--no-colors", str(out / "scripts" / f"{name}.smt3")]
            try:
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
                answer.write_text("".join(l + "\n" for l in (p.stdout + p.stderr).splitlines()
                                          if not l.startswith("Picked up ")))
            except subprocess.TimeoutExpired:
                answer.write_text("TIMEOUT\n")
        if re.search(r"^unsat$", answer.read_text(), re.M) and not result.exists():
            try:
                p = subprocess.run([checker, "--remaining", "--links", str(answer)],
                                   capture_output=True, text=True, timeout=300)
                result.write_text(p.stdout + p.stderr)
            except subprocess.TimeoutExpired:
                result.write_text("TIMEOUT\n")

    todo = (out / "todo").read_text().split()
    with ThreadPoolExecutor(jobs) as pool:
        for i, _ in enumerate(pool.map(one, todo), 1):
            if i % 100 == 0:
                print(f"{i}/{len(todo)}", flush=True)


def verdict(out, name):
    """(outcome, reason) of a script that was run."""
    answer = (out / "ans" / f"{name}.txt").read_text()
    lines = answer.splitlines()
    if re.search(r"^sat$", answer, re.M):
        return "WRONG ANSWER", "Inox answers sat on a query without solutions"
    if not re.search(r"^unsat$", answer, re.M):
        errors = [l for l in lines if re.search(r"Error|Exception|Fatal|error|TIMEOUT|unknown", l)]
        return "no answer", " ".join((errors or lines or ["nothing"])[:2])[:300]
    if "(inox-certificate" not in answer:
        reason = [l for l in lines if re.search(r"certificate|proof|trust", l, re.I)]
        return "no certificate", " ".join(reason[:2])[:300] or "unsat without a certificate"
    res = (out / "res" / f"{name}.out").read_text()
    if re.search(r"^certify holds of (\d+) of \1 certificates", res, re.M):
        return "accepted", ""
    why = [l for l in res.splitlines() if l.startswith("not shown ")]
    if why:
        return "refused", why[0].split(": ", 1)[1][:400]
    return "checker fails", " ".join(res.splitlines()[:3])[:400]


def table(out):
    rows = index(out)
    status = dict(l.split("\t", 1) for l in (out / "status.tsv").read_text().splitlines())
    lines = []
    for name, (op, shape, mode) in rows.items():
        if name in status:
            outcome, reason = status[name].split("\t", 1)
        else:
            outcome, reason = verdict(out, name)
        lines.append((op, shape, mode, outcome, reason.replace("\t", " "), name))
    (out / "table.tsv").write_text("operation\tshape\tfunction-equality\toutcome\treason\tscript\n"
                                   + "".join("\t".join(l) + "\n" for l in lines))
    count = Counter(l[3] for l in lines)
    reasons = defaultdict(list)
    for op, shape, mode, outcome, reason, _ in lines:
        if outcome not in ("accepted", "covered"):
            key = re.sub(r"[\w$]+![\w$!]+|\d+", "N", reason)
            reasons[(outcome, key)].append(f"{op} at {shape}" + ("" if mode == "none" else f" ({mode})"))
    md = ["| Outcome | Scripts |", "|---|---|"] + [f"| {k} | {v} |" for k, v in count.most_common()]
    md += ["", "| Outcome | Reason | Scripts | Pairs, the first of them |", "|---|---|---|---|"]
    for (outcome, reason), where in sorted(reasons.items(), key=lambda r: -len(r[1])):
        md.append(f"| {outcome} | {reason.replace('|', '/')} | {len(where)} | {'; '.join(where[:6])} |")
    (out / "table.md").write_text("\n".join(md) + "\n")
    print(dict(count))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("command", choices=["generate", "missing", "run", "table"])
    parser.add_argument("out", type=Path)
    parser.add_argument("rest", nargs="*")
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    out = args.out.resolve()
    if args.command == "generate":
        generate(out)
    elif args.command == "missing":
        missing(out, args.rest)
    elif args.command == "run":
        run(out, args.rest[0], args.jobs)
    else:
        table(out)


if __name__ == "__main__":
    main()
