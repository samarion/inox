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
  *  - for a value `q` of `Q` that is free (a free variable, a read of a collection, the result of
  *    an application of a free function, and so on, which are typed as their invariants would be)
  *    or whose representative is read (`rep(q)` in the program), `q` is the class of its
  *    representative: `q == abs_Q(rep(q))`, and the representative is typed as a free value of
  *    `R`. The application isn't typed again, so this stops;
  *  - for each pair of values `abs_Q(r1)` and `abs_Q(r2)`, constructions of the program or values
  *    of the previous kind, under both of their blockers, the classes are equal iff the
  *    representations are equivalent: `abs_Q(r1) == abs_Q(r2) <==> eqv(r1, r2)`, where `eqv` is
  *    unrolled like any call. This is quadratic in the number of values of each type, as the
  *    equalities of lambdas are, so the pairs are related a generation after their values are
  *    registered, and a model is not trusted before that;
  *  - a construction whose representative is read is a pair of the same value with two
  *    representations, its own and its representative, which says that the two are equivalent:
  *    `eqv(rep(abs_Q(r)), r)`. Such a value is related to the other values through one of its
  *    representations only. A construction whose representative isn't read says nothing of it;
  *  - an equality `q1 == q2` of the program is said to be `eqv` of the representations of `q1` and
  *    `q2` where it is, without waiting for the pair (see [[TemplateGenerator]]): most proofs
  *    need no other pair. Where the equality is refuted, the body of an `eqv` that quantifies is
  *    encoded there, at that polarity.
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
      relatingQuotients = true
      val tmplClauses = try mkClauses0(pathVar, body, bindings) finally relatingQuotients = false

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, args zip argsT, tmplClauses,
        source = Some((None, body))
      )

      val res = new QuotientPairTemplate(tpe, contents)
      quotientCaches.templates(tpe) = res
      res
    })
  }

  /** Two values `abs1` and `abs2` of the quotient type `tpe`, of the representations `rep1` and `rep2`. */
  private[unrolling] case class QuotientPair(tpe: ADTType, rep1: Encoded, rep2: Encoded, abs1: Encoded, abs2: Encoded)

  private def relate(blocker: Encoded, pair: QuotientPair): Clauses =
    Rule.Unfold(QuotientPairTemplate(pair.tpe), blocker,
      Seq(Left(pair.rep1), Left(pair.rep2), Left(pair.abs1), Left(pair.abs2)), None).clauses

  /** The clauses that relate the value `abs`, the application of the free function of the
    * quotient type `tpe` to `rep` under `blocker`, to the values of its type registered so far. */
  def registerQuotientValue(blocker: Encoded, tpe: Type, rep: Encoded, abs: Encoded): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    val value = (blocker, rep, abs)
    val state = quotientManager.state.get
    val known = state.values.getOrElse(adt, Seq.empty)
    val aliases = state.aliases.getOrElse(adt, Seq.empty)
    // whether the value `v` is registered wherever `blocker` holds
    def covers(v: (Encoded, Encoded, Encoded)): Boolean = v._1 == blocker || blockerPath(blocker).contains(v._1)
    if ((known ++ aliases).exists(v => v._2 == rep && v._3 == abs && covers(v))) Seq.empty else {
      val clauses = new scala.collection.mutable.ListBuffer[Encoded]

      known.find(v => v._3 == abs && covers(v)) match {
        case Some(v) =>
          // Another representation of a registered value, which is equivalent to that value's:
          // the value is already related to the other values through it
          quotientManager.state.update(s => s.copy(aliases = s.aliases.updated(adt, aliases :+ value)))
          val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(blocker, v._1))
          clauses ++= blockerClauses
          clauses ++= relate(pairBlocker, QuotientPair(adt, rep, v._2, abs, v._3))
        case None =>
          // The pairs are related at the next generation: the equalities of the program are
          // related where they are (see [[TemplateGenerator]]), and often need no other pair
          quotientManager.state.update(s => s.copy(values = s.values.updated(adt, known :+ value)))
          for (v <- known) {
            val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(blocker, v._1))
            clauses ++= blockerClauses
            quotientManager.state.update(s => s.copy(pairs = s.pairs.register(pairBlocker,
              nextGeneration(currentGeneration), OrderedSet(QuotientPair(adt, rep, v._2, abs, v._3)))))
          }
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
  private[unrolling] case class QuotientState(
    values: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    aliases: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    pairs: Pending[Encoded, QuotientPair])

  private[unrolling] object quotientManager extends Manager {
    private[QuotientTemplates] val state = new Snapshots(QuotientState(OrderedMap.empty, OrderedMap.empty, Pending.empty))
    private val negations: MutableMap[Encoded, Encoded] = MutableOrderedMap.empty

    val incrementals: Seq[IncrementalState] = Seq(state)

    def unrollGeneration: Option[Int] = state.get.pairs.generation

    // a model is one of the program once its pairs of values are related
    def satisfactionAssumptions: Seq[Encoded] =
      state.get.pairs.keys.toSeq.map(b => negations.getOrElseUpdate(b, mkNot(b)))
    def refutationAssumptions: Seq[Encoded] = Seq.empty

    def promoteBlocker(b: Encoded): Boolean = state.get.pairs.promote(b) match {
      case Some(pairs) =>
        state.update(_.copy(pairs = pairs))
        true
      case None =>
        false
    }

    def unroll: Clauses = if (state.get.pairs.isEmpty) Seq.empty else {
      val newClauses = new scala.collection.mutable.ListBuffer[Encoded]

      val (due, rest) = state.get.pairs.dequeue
      state.update(_.copy(pairs = rest))
      for ((blocker, _, pairs) <- due; pair <- pairs) {
        newClauses ++= relate(blocker, pair)
      }

      reporter.debug("Relating quotient values (" + newClauses.size + ")")
      for (cl <- newClauses) {
        reporter.debug("  . " + cl)
      }

      newClauses.toSeq
    }
  }
}
