/* Copyright 2009-2026 EPFL, Lausanne */

// pairs FILE...: for each SMT-LIB file, the operations of Inox that its queries have, each with the
// shape of the type that it works on, as `file<TAB>operation<TAB>shape` lines. Both are read from the
// trees that Inox's own parser builds: the operation is the class of the expression, so that no
// operation can be missed, and the shape is the constructor of the type with those of its arguments.
// `features.py` compiles and runs this.

import inox.trees.{_, given}

object Pairs {
  private def head(t: Type): String = t match {
    case BooleanType() => "Bool"
    case IntegerType() => "Int"
    case BVType(signed, _) => if (signed) "BVs" else "BVu"
    case FPType(_, _) => "FP"
    case RoundingMode => "RM"
    case _: TypeParameter => "Param"
    case _: TupleType => "Tuple"
    case _: SetType => "Set"
    case _: BagType => "Bag"
    case _: MapType => "Map"
    case _: FunctionType => "Fn"
    case _: ADTType => "ADT"
    case _: PiType => "Pi"
    case _: SigmaType => "Sigma"
    case _: RefinementType => "Ref"
    case _ => t.getClass.getSimpleName.stripSuffix("$").stripSuffix("Type")
  }

  private def shape(t: Type): String = t match {
    case TupleType(ts) => ts.map(head).mkString("Tuple[", ",", "]")
    case SetType(a) => s"Set[${head(a)}]"
    case BagType(a) => s"Bag[${head(a)}]"
    case MapType(a, b) => s"Map[${head(a)},${head(b)}]"
    case FunctionType(from, to) => from.map(head).mkString("Fn[", ",", s"->${head(to)}]")
    case ADTType(_, tps) => tps.map(head).mkString("ADT[", ",", "]")
    case PiType(params, to) => params.map(p => head(p.tpe)).mkString("Pi[", ",", s"->${head(to)}]")
    case SigmaType(params, to) => (params.map(_.tpe) :+ to).map(head).mkString("Sigma[", ",", "]")
    case RefinementType(vd, _) => s"Ref[${head(vd.tpe)}]"
    case _ => head(t)
  }

  private def pairs(symbols: Symbols, query: Expr): Set[(String, String)] = {
    given Symbols = symbols
    val res = scala.collection.mutable.Set.empty[(String, String)]
    val seen = scala.collection.mutable.Set.empty[Type]

    def tpe(t: Type): Unit = if (seen.add(t)) t match {
      case RefinementType(vd, pred) => tpe(vd.tpe); expr(pred)
      case PiType(params, to) => params.foreach(p => tpe(p.tpe)); tpe(to)
      case SigmaType(params, to) => params.foreach(p => tpe(p.tpe)); tpe(to)
      case inox.trees.NAryType(ts, _) => ts.foreach(tpe)
    }

    def expr(e: Expr): Unit = {
      val op = e.getClass.getSimpleName.stripSuffix("$")
      def add(t: Type): Unit = res += ((op, shape(t)))
      // the type that a term is declared with, which `getType` widens: its refinements and the
      // dependencies of its components
      def declared(e: Expr): Type = e match {
        case v: Variable => v.tpe
        case _ => e.getType
      }
      val inox.trees.Operator(es, _) = e: @unchecked
      e match {
        case Forall(params, _) => params.foreach(p => add(p.tpe))
        case v: Variable => add(v.tpe)
        case Let(_, value, _) => add(declared(value))
        case IfExpr(_, thenn, _) => add(declared(thenn))
        case Assume(_, body) => add(declared(body))
        case ElementOfSet(_, set) => add(declared(set))
        case MultiplicityInBag(_, bag) => add(declared(bag))
        case MapMerge(_, map, _) => add(declared(map))
        case FiniteSet(_, base) => add(SetType(base))
        case FiniteBag(_, base) => add(BagType(base))
        case FiniteMap(_, _, from, to) => add(MapType(from, to))
        case FPAdd(_, x, _) => add(declared(x))
        case FPSub(_, x, _) => add(declared(x))
        case FPMul(_, x, _) => add(declared(x))
        case FPDiv(_, x, _) => add(declared(x))
        case FPFMA(_, x, _, _) => add(declared(x))
        case FPRound(_, x) => add(declared(x))
        case Sqrt(_, x) => add(declared(x))
        case FPCast(_, _, _, x) => add(declared(x))
        case FPToBV(_, _, _, x) => add(declared(x))
        case FunctionInvocation(id, _, _) => add(symbols.getFunction(id).returnType)
        case Error(tpe, _) => add(tpe)
        case UninterpretedCall(_, _, _, tpe) => add(tpe match {
          case FunctionType(_, to) => to
          case PiType(_, to) => to
          case _ => e.getType
        })
        case _: (Lambda | ADT | Tuple | IntToBV) => add(e.getType)
        case _ => add(es.headOption.fold(e.getType)(declared))
      }
      e match {
        case v: Variable => tpe(v.tpe)
        case Let(vd, _, _) => tpe(vd.tpe)
        case Lambda(params, _) => params.foreach(p => tpe(p.tpe))
        case Forall(params, _) => params.foreach(p => tpe(p.tpe))
        case _ =>
      }
      es.foreach(expr)
    }

    expr(query)
    for (fd <- symbols.functions.values) {
      fd.params.foreach(p => tpe(p.tpe))
      tpe(fd.returnType)
      fd.fullBody match {
        case _: UninterpretedCall => // a declaration
        case body => expr(body)
      }
    }
    for (sort <- symbols.sorts.values; cons <- sort.constructors; field <- cons.fields) tpe(field.tpe)
    res.toSet
  }

  def main(args: Array[String]): Unit = for (name <- args) {
    val file = new java.io.File(name)
    try {
      val queries =
        if (name.endsWith(".smt3")) inox.smtlib3.Parser(file).parseQueries
        else inox.tip.Parser(file).parseQueries
      val all = queries.flatMap(q => pairs(q.program.symbols, q.expr)).distinct.sorted
      for ((op, sh) <- all) println(s"$name\t$op\t$sh")
    } catch {
      case scala.util.control.NonFatal(e) => println(s"$name\tERROR\t${String.valueOf(e.getMessage).linesIterator.take(2).mkString(" ")}")
    }
  }
}
