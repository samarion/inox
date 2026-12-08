/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

import inox.collections.*

import utils._

import scala.collection.mutable.{Map => MutableMap}

/** Relates the values of quotients (see [[ast.Definitions.IsQuotient]]).
  *
  * The solvers compare the values of a quotient with their own equality, so that the quotient
  * can be the element type of sets, bags and maps, and every function respects that equality.
  * A value of a quotient `Q` with representation `R` and equivalence `eqv` is the class of a
  * representation, and the solver sees the classes as their representatives: the values of `Q` in
  * the solver are the constructions `abs(r)` of `Q` where `r` is the representative of its class.
  * The construction `abs(r)` of the program is therefore not the constructor of `Q`, but the
  * application of a first-order function `abs_Q` of the underlying solver (see [[TemplateGenerator.quotientClass]]), and the
  * selector `rep` gives the representative of a class. The clauses are:
  *  - for a construction `abs(r)` of the program, the representative of its class is equivalent
  *    to `r`: `eqv(rep(abs_Q(r)), r)`;
  *  - for a free value `q` of `Q` (a free variable, a read of a collection, the result of an
  *    application of a free function, and so on, which are typed as their invariants would be),
  *    `q` is the class of its representative: `q == abs_Q(rep(q))`. The application isn't typed
  *    again, so this stops;
  *  - for each pair of applications `abs_Q(r1)` and `abs_Q(r2)` of the previous kinds, under both
  *    of their blockers, the classes are equal iff the representations are equivalent:
  *    `abs_Q(r1) == abs_Q(r2) <==> eqv(r1, r2)`, where `eqv` is unrolled like any call. This is
  *    quadratic in the number of such applications of each type, as the equalities of lambdas are.
  *
  * These clauses are satisfiable when `eqv` is an equivalence: take the classes of `eqv` as the
  * values of `Q`, `abs_Q` as the projection and `rep` as any choice of representatives. They hold
  * under the semantics of the evaluator, where two values of `Q` are equal iff their
  * representations are equivalent, as long as the functions of the program that read the
  * representation of a value respect `eqv`: `rep(abs(r))` is then `r`, and the solver's
  * representative is equivalent to it. Nothing checks that, nor that `eqv` is an equivalence.
  */
trait QuotientTemplates { self: Templates =>
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  /** The caches of the quotient templates, which push and pop leave as they are. */
  private object quotientCaches {
    /** The template of the pairs of values of each quotient type (see [[QuotientPairTemplate]]). */
    val templates: MutableMap[ADTType, QuotientPairTemplate] = MutableOrderedMap.empty
  }

  /** The template that relates two values `a1 = abs_Q(r1)` and `a2 = abs_Q(r2)` of the quotient type
    * `tpe`: `a1 == a2 <==> eqv(r1, r2)`. */
  class QuotientPairTemplate private(val tpe: ADTType, val contents: TemplateContents) extends Template

  object QuotientPairTemplate {
    def apply(tpe: ADTType): QuotientPairTemplate = quotientCaches.templates.getOrElse(tpe, {
      val sort = tpe.getSort
      val repTpe = sort.constructors.head.fields.head.getType
      val eqv = sort.definition.quotient.get

      val reps @ Seq(r1, r2) = Seq("r1", "r2").map(s => Variable.fresh(s, repTpe))
      val abss @ Seq(a1, a2) = Seq("a1", "a2").map(s => Variable.fresh(s, tpe))
      val args = reps ++ abss
      val argsT = args.map(encodeSymbol)

      val pathVar = Variable.fresh("b", BooleanType(), true)
      val pathVarT = encodeSymbol(pathVar)

      val body = Equals(Equals(a1, a2), FunctionInvocation(eqv.id, tpe.tps, Seq(r1, r2)))
      val bindings = (args zip argsT).toOrderedMap + (pathVar -> pathVarT)
      val tmplClauses = mkClauses0(pathVar, body, bindings)

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, args zip argsT, tmplClauses,
        source = Some((None, body))
      )

      val res = new QuotientPairTemplate(tpe, contents)
      quotientCaches.templates(tpe) = res
      res
    })
  }

  /** The clauses that relate the value `abs`, the application of the free function of the
    * quotient type `tpe` to `rep` under `blocker`, to the values of its type registered so far. */
  def registerQuotientValue(blocker: Encoded, tpe: Type, rep: Encoded, abs: Encoded): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    val value = (blocker, rep, abs)
    val known = quotientManager.state.get.values.getOrElse(adt, Seq.empty)
    if (known.contains(value)) Seq.empty else {
      quotientManager.state.update(s => s.copy(values = s.values.updated(adt, known :+ value)))

      val clauses = new scala.collection.mutable.ListBuffer[Encoded]
      for ((b2, rep2, abs2) <- known if abs2 != abs) {
        val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(blocker, b2))
        clauses ++= blockerClauses
        clauses ++= Rule.Unfold(QuotientPairTemplate(adt), pairBlocker,
          Seq(Left(rep), Left(rep2), Left(abs), Left(abs2)), None).clauses
      }

      reporter.debug("Relating the quotient value " + asString(abs) + " (" + clauses.size + ")")
      for (cl <- clauses) {
        reporter.debug("  . " + cl)
      }

      clauses.toSeq
    }
  }

  /** The state of [[quotientManager]], which push saves and pop restores as a whole.
    *
    * @param values the values of each quotient type, with their blockers and representations, in the
    *               order in which they were registered */
  private[unrolling] case class QuotientState(values: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]])

  private[unrolling] object quotientManager extends Manager {
    private[QuotientTemplates] val state = new Snapshots(QuotientState(OrderedMap.empty))

    val incrementals: Seq[IncrementalState] = Seq(state)

    def unrollGeneration: Option[Int] = None
    def unroll: Clauses = Seq.empty
    def satisfactionAssumptions: Seq[Encoded] = Seq.empty
    def refutationAssumptions: Seq[Encoded] = Seq.empty
    def promoteBlocker(b: Encoded): Boolean = false
  }
}
