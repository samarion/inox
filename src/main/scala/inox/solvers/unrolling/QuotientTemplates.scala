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
  *    an application of a free function, and so on, which are typed as their invariants would be),
  *    `q` is the class of its representative: `q == abs_Q(rep(q))`, and the representative is
  *    typed as a free value of `R`. The application isn't typed again, so this stops;
  *  - for each pair of values `abs_Q(r1)` and `abs_Q(r2)`, constructions of the program or values
  *    of the previous kind, under both of their blockers, the classes are equal iff the
  *    representations are equivalent: `abs_Q(r1) == abs_Q(r2) <==> eqv(r1, r2)`, where `eqv` is
  *    unrolled like any call. This is quadratic in the number of values of each type, as the
  *    equalities of lambdas are;
  *  - a read `rep(q)` of the program is a variable `v`. If `q` is known to be built from `r`
  *    (the term of `q` is a construction `abs(r)`, or a call that returns one), the read is the
  *    representation: `v == r`. Otherwise it is the representative, `v == rep(q)`, and `q` is
  *    typed as a free value is. The value is known where the template is generated if it is built
  *    there, and otherwise when the read is instantiated: at once if its term is registered as
  *    built, and after the calls of the next generation are unfolded if not, as the term may be
  *    one of these calls. A model is not trusted before that;
  *  - an equality `q1 == q2` of the program that is refuted is said to be `eqv` of the
  *    representations of `q1` and `q2` where it is when `eqv` quantifies (see
  *    [[TemplateGenerator]]): the body of `eqv` is encoded there at that polarity, as for the
  *    equalities of sorts.
  *
  * These clauses are satisfiable when `eqv` is an equivalence and the functions of the program that
  * read the representation of a value respect it: take the classes of `eqv` as the values of `Q`,
  * `abs_Q` as the projection and `rep` as any choice of representatives. A function that respects
  * `eqv` is the same of every representation of a value, so reading a built value as the
  * representation it is built from, which is what the evaluator does, defines the same function as
  * reading its representative. Nothing checks that the functions respect `eqv`, nor that `eqv` is an
  * equivalence: where they don't, the clauses are inconsistent (the calls of a function that reads
  * the first component of an unordered pair are equal on `abs((1, 2))` and `abs((2, 1))`, and are
  * `1` and `2`), so the users of quotients must ensure it, as Stainless does with the congruence
  * laws of the functions of a quotient class.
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
    /** The templates of the reads of the representatives of each quotient type (see [[QuotientReadTemplate]]). */
    val reads: MutableMap[(ADTType, Boolean), QuotientReadTemplate] = MutableOrderedMap.empty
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

  /** The template of the read `v` of the representative of the value `q` of the quotient type
    * `tpe`: the representation `r` that `q` is built from if it is known to be built (`v == r`),
    * and the representative of the class otherwise (`v == rep(q)`), where `q` is typed as a free
    * value is. */
  class QuotientReadTemplate private(val tpe: ADTType, val built: Boolean, val contents: TemplateContents) extends Template

  object QuotientReadTemplate {
    def apply(tpe: ADTType, built: Boolean): QuotientReadTemplate = quotientCaches.reads.getOrElse(tpe -> built, {
      val sort = tpe.getSort
      val repVd = sort.constructors.head.fields.head
      val q = Variable.fresh("q", tpe)
      val v = Variable.fresh("v", repVd.getType)
      val r = Variable.fresh("r", repVd.getType)
      val args = if (built) Seq(q, v, r) else Seq(q, v)
      val argsT = args.map(encodeSymbol)

      val pathVar = Variable.fresh("b", BooleanType(), true)
      val pathVarT = encodeSymbol(pathVar)
      val bindings = (args zip argsT).toOrderedMap + (pathVar -> pathVarT)

      val body = Equals(v, if (built) r else ADTSelector(q, repVd.id))
      relatingQuotients = true
      val tmplClauses = try {
        val clauses = mkClauses0(pathVar, body, bindings)
        if (built) clauses else clauses ++ mkClauses1(pathVar, tpe, q, bindings)(using FreeGenerator)
      } finally relatingQuotients = false

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, args zip argsT, tmplClauses,
        source = Some((None, body))
      )

      val res = new QuotientReadTemplate(tpe, built, contents)
      quotientCaches.reads(tpe -> built) = res
      res
    })
  }

  /** Records that `abs` is a term of a value of the quotient type `tpe` that is built from `rep`. */
  def registerQuotientResult(blocker: Encoded, tpe: Type, rep: Encoded, abs: Encoded): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    quotientManager.state.update(s => s.copy(built =
      s.built.updated(adt, s.built.getOrElse(adt, Seq.empty) :+ (blocker, rep, abs))))
    Seq.empty
  }

  /** The clauses that define `rep`, the read of the representative of the value `value` of the
    * quotient type `tpe` under `blocker`. A value that isn't known to be built is read at the next
    * generation, once the calls that are registered with the read are unfolded: the value may be
    * the result of one of them (see [[registerQuotientResult]]). */
  def registerQuotientRead(blocker: Encoded, tpe: Type, value: Encoded, rep: Encoded): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    if (builtFrom(adt, value).isDefined) readQuotient(blocker, QuotientReading(adt, value, rep)) else {
      quotientManager.state.update(s => s.copy(reads = s.reads.register(blocker,
        nextGeneration(currentGeneration), OrderedSet(QuotientReading(adt, value, rep)))))
      Seq.empty
    }
  }

  private[unrolling] case class QuotientReading(tpe: ADTType, value: Encoded, rep: Encoded)

  // The term of a built value is only met where the value is built, or in what unfolds from
  // there (the body of a call on it, and so on), so the blocker of the construction holds
  private def builtFrom(tpe: ADTType, value: Encoded): Option[Encoded] =
    quotientManager.state.get.built.getOrElse(tpe, Seq.empty).find(_._3 == value).map(_._2)

  private def readQuotient(blocker: Encoded, read: QuotientReading): Clauses = {
    val clauses = builtFrom(read.tpe, read.value) match {
      case Some(r) =>
        Rule.Unfold(QuotientReadTemplate(read.tpe, true), blocker, Seq(Left(read.value), Left(read.rep), Left(r)), None).clauses
      case None =>
        Rule.Unfold(QuotientReadTemplate(read.tpe, false), blocker, Seq(Left(read.value), Left(read.rep)), None).clauses
    }

    reporter.debug("Reading the quotient value " + asString(read.value) + " (" + clauses.size + ")")
    for (cl <- clauses) {
      reporter.debug("  . " + cl)
    }

    clauses
  }

  /** Two values `abs1` and `abs2` of the quotient type `tpe`, of the representations `rep1` and `rep2`. */
  private[unrolling] case class QuotientPair(tpe: ADTType, rep1: Encoded, rep2: Encoded, abs1: Encoded, abs2: Encoded)

  private def relate(blocker: Encoded, pair: QuotientPair): Clauses =
    Rule.Unfold(QuotientPairTemplate(pair.tpe), blocker,
      Seq(Left(pair.rep1), Left(pair.rep2), Left(pair.abs1), Left(pair.abs2)), None).clauses

  /** The clauses that relate the value `abs`, the application of the free function of the
    * quotient type `tpe` to `rep` under `blocker`, to the values of its type registered so far. */
  def registerQuotientValue(blocker: Encoded, tpe: Type, rep: Encoded, abs: Encoded, built: Boolean): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    if (built) quotientManager.state.update(s => s.copy(built =
      s.built.updated(adt, s.built.getOrElse(adt, Seq.empty) :+ (blocker, rep, abs))))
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
          // Another representation of a registered value (the representative of a built value that
          // is typed as a free one), which is equivalent to that value's: the value is already
          // related to the other values through it
          quotientManager.state.update(s => s.copy(aliases = s.aliases.updated(adt, aliases :+ value)))
          val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(blocker, v._1))
          clauses ++= blockerClauses
          clauses ++= relate(pairBlocker, QuotientPair(adt, rep, v._2, abs, v._3))
        case None =>
          quotientManager.state.update(s => s.copy(values = s.values.updated(adt, known :+ value)))
          // The value is equal to itself, so its representation is equivalent to itself: a proof
          // that two representations are equivalent often rests on what this unfolds to
          clauses ++= relate(blocker, QuotientPair(adt, rep, rep, abs, abs))
          for (v <- known) {
            val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(blocker, v._1))
            clauses ++= blockerClauses
            clauses ++= relate(pairBlocker, QuotientPair(adt, rep, v._2, abs, v._3))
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
    *               order in which they were registered
    * @param aliases the other representations of these values, which are related to them only
    * @param built the terms of the values that are built, with the representations they are built from
    * @param reads the reads of the values that aren't known to be built, which are defined with
    *              their blocker */
  private[unrolling] case class QuotientState(
    values: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    aliases: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    built: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    reads: Pending[Encoded, QuotientReading])

  private[unrolling] object quotientManager extends Manager {
    private[QuotientTemplates] val state = new Snapshots(
      QuotientState(OrderedMap.empty, OrderedMap.empty, OrderedMap.empty, Pending.empty))
    private val negations: MutableMap[Encoded, Encoded] = MutableOrderedMap.empty

    val incrementals: Seq[IncrementalState] = Seq(state)

    def unrollGeneration: Option[Int] = state.get.reads.generation

    // a read that isn't defined yet has any value
    def satisfactionAssumptions: Seq[Encoded] =
      state.get.reads.keys.toSeq.map(b => negations.getOrElseUpdate(b, mkNot(b)))
    def refutationAssumptions: Seq[Encoded] = Seq.empty

    def promoteBlocker(b: Encoded): Boolean = state.get.reads.promote(b) match {
      case Some(reads) =>
        state.update(_.copy(reads = reads))
        true
      case None =>
        false
    }

    // after the calls of the generation are unfolded (see [[registerQuotientRead]])
    def unroll: Clauses = if (state.get.reads.isEmpty) Seq.empty else {
      val (due, rest) = state.get.reads.dequeue
      state.update(_.copy(reads = rest))
      (for ((blocker, _, reads) <- due; read <- reads) yield readQuotient(blocker, read)).flatten
    }
  }
}
