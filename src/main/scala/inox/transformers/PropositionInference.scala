/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package transformers

import inox.collections.*


/** Types the propositions that a program declares as booleans (see [[ast.Types.PropType]]).
  *
  * The input formats only have booleans, so under propositional quantifiers, a function that
  * returns a quantifier is declared to return a boolean, a variable that names one is declared
  * as a boolean, and a parameter or a field that is given one is declared as a boolean. This
  * makes these functions predicate definitions, and these variables, parameters and fields
  * propositions. The same goes for the functions that return propositions, which are declared
  * to return booleans, and for the tuples and maps that hold them. Programs without
  * propositions are left as they are.
  *
  * A generic function that compares the values of a type parameter, such as
  * `def incl[T](a: Set[T], b: Set[T]) = a.subsetOf(b)`, is a predicate where the parameter stands for a
  * type that contains functions, and returns a boolean otherwise. It gets a version of its own for
  * the calls at such types, whose type parameters are flagged with
  * [[ast.Definitions.MayContainFunctions]].
  *
  * The inference only follows the propositions of the program: it doesn't check that they are
  * used as such. A function that branches on a parameter that is given a proposition doesn't
  * type once that parameter is a proposition.
  */
trait PropositionInference extends SymbolTransformer {
  val s: ast.Trees
  val t: s.type
  import s._

  /** The type `declared` where the booleans that are propositions in `actual` are propositions:
    * the type itself, the result of a function type, the components of a tuple or the values of
    * a map. The refinements of `declared` are kept: they state what holds of the proposition.
    * This is `None` if nothing changes. */
  protected def asProposition(declared: Type, actual: Type): Option[Type] = (declared, actual) match {
    case (BooleanType(), PropType()) => Some(PropType().copiedFrom(declared))
    case (RefinementType(vd, pred), _) => asProposition(vd.tpe, actual).map { underlying =>
      val newVd = vd.copy(tpe = underlying).copiedFrom(vd)
      val newPred = exprOps.replaceFromSymbols(OrderedMap(vd -> newVd.toVariable), pred)
      RefinementType(newVd, newPred).copiedFrom(declared)
    }
    case (FunctionType(from, to), FunctionType(from2, to2)) if from.size == from2.size =>
      asProposition(to, to2).map(FunctionType(from, _).copiedFrom(declared))
    case (TupleType(tps), TupleType(tps2)) if tps.size == tps2.size =>
      val inferred = tps.zip(tps2).map((tp, tp2) => asProposition(tp, tp2))
      if (inferred.forall(_.isEmpty)) None
      else Some(TupleType(tps.zip(inferred).map((tp, tpe) => tpe.getOrElse(tp))).copiedFrom(declared))
    case (MapType(from, to), MapType(_, to2)) =>
      asProposition(to, to2).map(MapType(from, _).copiedFrom(declared))
    case _ => None
  }

  /** The expression `e`, where the variables that a `Let` binds to a proposition, or to a
    * function that returns one, but declares with booleans are declared with propositions. */
  def transform(e: Expr)(using Symbols): Expr = {
    object inferrer extends ConcreteSelfTreeTransformer {
      override def transform(e: Expr): Expr = e match {
        case Let(vd, value, body) =>
          val newValue = transform(value)
          asProposition(vd.tpe, newValue.getType) match {
            case Some(tpe) =>
              val newVd = vd.copy(tpe = tpe).copiedFrom(vd)
              val newBody = exprOps.replaceFromSymbols(OrderedMap(vd -> newVd.toVariable), body)
              Let(newVd, newValue, transform(newBody)).copiedFrom(e)
            case None =>
              Let(vd, newValue, transform(body)).copiedFrom(e)
          }
        case _ => super.transform(e)
      }
    }
    inferrer.transform(e)
  }

  /** The program `syms` and the expressions `es` over it, where each call of a generic function
    * at types that contain functions, whose values it compares, calls a version of the function
    * for such types (see [[ast.TypeOps.misusedTypeParameters]]). A function has one version for
    * each set of type parameters that contain functions, so there are finitely many of them, also
    * when functions call each other at ever larger types. */
  private def instantiate(syms: Symbols, es: Seq[Expr]): (Symbols, Seq[Expr]) = {
    var versions: Map[(Identifier, Set[Int]), Identifier] = OrderedMap.empty
    val pending = scala.collection.mutable.Queue.empty[FunDef]

    def version(id: Identifier, functional: Set[Int]): Identifier = versions.getOrElse((id, functional), {
      val fd = syms.getFunction(id)
      val tparams = fd.tparams.zipWithIndex.map { case (tpd, i) =>
        val tp = tpd.tp.freshen
        TypeParameterDef(if (functional(i)) tp.copy(flags = tp.flags :+ MayContainFunctions).copiedFrom(tp) else tp).copiedFrom(tpd)
      }
      val tfd = fd.typed(tparams.map(_.tp))(using syms)
      val params = tfd.params.foldLeft((Seq.empty[ValDef], OrderedMap.empty[ValDef, Expr]: Map[ValDef, Expr])) {
        case ((params, subst), vd) =>
          val param = vd.copy(id = vd.id.freshen, tpe = typeOps.replaceFromSymbols(subst, vd.tpe)).copiedFrom(vd)
          (params :+ param, subst + (vd -> param.toVariable))
      }
      val newFd = new FunDef(id.freshen, tparams, params._1,
        typeOps.replaceFromSymbols(params._2, tfd.returnType),
        exprOps.freshenLocals(exprOps.replaceFromSymbols(params._2, tfd.fullBody)),
        tfd.flags).copiedFrom(fd)
      versions = versions.updated((id, functional), newFd.id)
      pending += newFd
      newFd.id
    })

    object caller extends ConcreteSelfTreeTransformer {
      override def transform(e: Expr): Expr = super.transform(e) match {
        case fi @ FunctionInvocation(id, tps, args) =>
          val functional = syms.misusedTypeParameters(id, tps)
          if (functional.isEmpty) fi else FunctionInvocation(version(id, functional), tps, args).copiedFrom(fi)
        case e => e
      }
    }

    val newEs = es.map(caller.transform(_))
    val called = syms.transform(caller)
    if (versions.isEmpty) (syms, es) else {
      val added = scala.collection.mutable.ListBuffer.empty[FunDef]
      while (pending.nonEmpty) added += caller.transform(pending.dequeue())
      (called.withFunctions(added.toSeq), newEs)
    }
  }

  /** The program `syms` and the expression `e` over it, such as a query, with their propositions
    * inferred. */
  def transform(syms: Symbols, e: Expr): (Symbols, Expr) = {
    val (instantiated, es) = instantiate(syms, Seq(e))
    val inferred = infer(instantiated)
    (inferred, transform(es.head)(using inferred))
  }

  override def transform(syms: Symbols): Symbols = infer(instantiate(syms, Seq.empty)._1)

  /** The symbols `syms`, where the variables that are bound to a proposition are propositions,
    * the functions whose body is a proposition return a proposition, and the parameters and the
    * fields that are given a proposition are propositions. The same goes for the types that
    * hold propositions (see [[asProposition]]). Each of these can make more expressions
    * propositions, so this iterates. */
  private def infer(syms: Symbols): Symbols = {
    val typed = syms.functions.values.flatMap { fd =>
      val body = transform(fd.fullBody)(using syms)
      val returnType = asProposition(fd.returnType, body.getType(using syms)).getOrElse(fd.returnType)
      if (body != fd.fullBody || returnType != fd.returnType)
        Some(fd.copy(fullBody = body, returnType = returnType).copiedFrom(fd))
      else None
    }.toSeq
    val newSyms = if (typed.isEmpty) syms else syms.withFunctions(typed)

    // the types of the parameters and of the fields that some call or construction gives a
    // proposition to, by function or constructor
    var params: Map[Identifier, Map[Int, Type]] = OrderedMap.empty
    var fields: Map[Identifier, Map[Int, Type]] = OrderedMap.empty
    def propositions(declared: Seq[ValDef], args: Seq[Expr]): Map[Int, Type] = (for {
      ((vd, arg), i) <- declared.zip(args).zipWithIndex if declared.size == args.size
      tpe <- asProposition(vd.tpe, arg.getType(using newSyms))
    } yield i -> tpe).toOrderedMap
    for (fd <- newSyms.functions.values) exprOps.preTraversal {
      case FunctionInvocation(id, _, args) =>
        for (callee <- newSyms.lookupFunction(id); tpes = propositions(callee.params, args) if tpes.nonEmpty)
          params = params.updatedWith(id)(ps => Some(ps.getOrElse(OrderedMap.empty) ++ tpes))
      case ADT(id, _, args) =>
        for (cons <- newSyms.lookupConstructor(id); tpes = propositions(cons.fields, args) if tpes.nonEmpty)
          fields = fields.updatedWith(id)(fs => Some(fs.getOrElse(OrderedMap.empty) ++ tpes))
      case _ =>
    } (fd.fullBody)

    val retyped = params.toSeq.map { case (id, tpes) =>
      val fd = newSyms.getFunction(id)
      val newParams = fd.params.zipWithIndex.map { case (vd, i) =>
        tpes.get(i).map(tpe => vd.copy(tpe = tpe).copiedFrom(vd)).getOrElse(vd)
      }
      val subst = fd.params.zip(newParams).collect { case (vd, nvd) if vd != nvd => vd -> nvd.toVariable }.toOrderedMap
      fd.copy(
        params = newParams,
        returnType = typeOps.replaceFromSymbols(subst, fd.returnType),
        fullBody = exprOps.replaceFromSymbols(subst, fd.fullBody)
      ).copiedFrom(fd)
    }

    val retypedSorts = fields.keySet.map(newSyms.getConstructor(_).sort).toSeq.distinct.map { id =>
      val sort = newSyms.getSort(id)
      sort.copy(constructors = sort.constructors.map { cons =>
        fields.get(cons.id).map { tpes =>
          cons.copy(fields = cons.fields.zipWithIndex.map { case (vd, i) =>
            tpes.get(i).map(tpe => vd.copy(tpe = tpe).copiedFrom(vd)).getOrElse(vd)
          })
        }.getOrElse(cons)
      }).copiedFrom(sort)
    }

    if (typed.isEmpty && retyped.isEmpty && retypedSorts.isEmpty) syms
    else infer(newSyms.withFunctions(retyped).withSorts(retypedSorts))
  }
}

object PropositionInference {
  def apply(trees: ast.Trees): PropositionInference { val s: trees.type; val t: trees.type } = {
    class Impl(override val s: trees.type, override val t: trees.type) extends PropositionInference
    new Impl(trees, trees)
  }
}
