/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package unrolling

import utils._

/** Checks the clauses and the assumptions of the unrolling against the rule kernel as it runs (see
  * [[RuleChecker]]). This is meant for tests: it records every clause that the rules build. */
object optCheckRules extends FlagOptionDef("check-rules", false)

/** What [[RuleChecker]] reports. Unlike the errors of the solver, it doesn't turn into an `Unknown`
  * answer, so a test that runs into it fails. */
class RuleCheckFailure(msg: String) extends Exception(msg)

/** Checks, while the solver runs, what the soundness of its proofs relies on (see [[RuleKernel]]):
  *  - every clause that the solver asserts is built by a rule. For [[Rule.Unfold]] and
  *    [[Rule.Instance]], these are the clauses that the generator gave for the template, once
  *    substituted, while the clauses of the items of the instantiation come from rules of their own.
  *    A template that is instantiated outside a rule fails the check right away;
  *  - every template that is logged has a source (see [[Source]]);
  *  - each fresh symbol that a rule introduces, the literal of a [[Rule.Define]] or of a
  *    [[Rule.Hypothesis]], or the root blocker of a [[Rule.Root]], is introduced by one rule
  *    application only, as their arguments require;
  *  - these symbols, with the targets of [[Rule.Enables]] rules and the elements of [[Rule.Outside]]
  *    rules, have an order in which each comes after the symbols that the other arguments of its
  *    rule mention (see [[checkInOrder]]), where the solver gives the symbols of its terms (see
  *    [[constantsOf]]);
  *  - every check whose unsatisfiable answer the solver returns only assumes the assumptions of
  *    the query and the completeness of the open conjunctions and disjunctions that refutations may
  *    assume (see [[OpenJunctions.AssumedComplete]]), and has no clauses that only restrict its
  *    models, such as those of the finite range check.
  *
  * These are the properties whose arguments span several places in the code. It doesn't build the
  * clauses of each rule a second time: [[Rule.clauses]] states each one in a line, and a second copy
  * would only repeat it. The solver calls it when [[optCheckRules]] is set, and the tests set it. */
trait RuleChecker { self: Templates =>
  import context.{given, _}

  /** Whether the rules are checked (see [[optCheckRules]]). */
  lazy val checkingRules: Boolean = options.findOptionOrDefault(optCheckRules)

  private[unrolling] object ruleCheckerState extends IncrementalStateWrapper {
    /** The clauses that the rules built. */
    private[RuleChecker] val built = new IncrementalSet[Encoded]

    /** The fresh symbols that the rules introduced, with the name of the rule. */
    private[RuleChecker] val introduced = new IncrementalMap[Encoded, String]

    /** The completeness assumptions that the refutation checks may make. */
    private[RuleChecker] val refutable = new IncrementalSet[Encoded]

    /** The rules that introduce a symbol, or may, in the order in which the solver applied them,
      * with the symbols that their other arguments mention (see [[checkInOrder]]). */
    private[RuleChecker] val steps = new IncrementalSeq[Step]

    val incrementals: Seq[IncrementalState] = Seq(built, introduced, refutable, steps)
  }

  import ruleCheckerState._

  /** The rule applications in progress, innermost first, each with the clauses that the generator
    * gave for its instantiation. */
  private var instantiations: List[(Rule, scala.collection.mutable.ListBuffer[Encoded])] = Nil

  private def fail(msg: String): Nothing = throw new RuleCheckFailure(msg)

  /** Whether the rules that the solver applies are logged (see [[logged]]), such as for the
    * certificates of its answers (see [[certificates.Certificates]]). */
  protected def loggingRules: Boolean = false

  /** Called, when [[loggingRules]], with each rule application of kind `kind`, its arguments (see
    * [[Rule.arguments]]) and the clauses that it builds: for [[Rule.Unfold]] and [[Rule.Instance]],
    * the clauses that the generator gave for `template`, the instantiated template contents with
    * the values of their symbols. */
  protected def logged(kind: String, arguments: Seq[(String, Seq[Encoded])],
                       template: Option[(TemplateContents, Map[Encoded, Encoded])], clauses: Clauses,
                       made: Seq[Encoded] = Seq.empty): Unit = ()

  private def tracking: Boolean = checkingRules || loggingRules

  /** The clauses that `build` builds for `rule`, which are recorded as its clauses. */
  private[unrolling] def applying(rule: Rule)(build: => Clauses): Clauses = if (!tracking) build else {
    val generated = scala.collection.mutable.ListBuffer.empty[Encoded]
    instantiations = (rule -> generated) :: instantiations
    val clauses = try build finally instantiations = instantiations.tail

    rule match {
      case _: Rule.Unfold | _: Rule.Instance => // logged as they are generated
      case _ => if (loggingRules && clauses.nonEmpty) logged(rule.productPrefix, rule.arguments, None, clauses)
    }

    if (checkingRules) {
      built ++= (rule match {
        case _: Rule.Unfold | _: Rule.Instance => generated
        case _ => clauses
      })

      val symbol = rule match {
        case Rule.Define(_, literal, _) => Some(literal)
        case Rule.Hypothesis(literal, _, _) => Some(literal)
        case Rule.Root(start) => Some(start)
        case _ => None
      }

      recordStep(rule)

      for (s <- symbol) introduced.get(s) match {
        case Some(other) =>
          fail(s"${asString(s)} is introduced by both a ${other} and a ${rule.productPrefix} rule")
        case None =>
          introduced += s -> rule.productPrefix
      }
    }

    clauses
  }

  /** The clauses that the generator gave for `contents`, substituted with `subst`, which give the
    * values of their start blocker and arguments and the symbols that replace their other symbols,
    * of which the instantiation makes `made`, and which the innermost rule application
    * instantiates. */
  private[unrolling] def generated(contents: TemplateContents, subst: Map[Encoded, Encoded], made: Seq[Encoded],
                                   clauses: Clauses): Clauses = {
    if (tracking) instantiations match {
      case (rule, gen) :: _ =>
        gen ++= clauses
        if (loggingRules && clauses.nonEmpty) {
          if (checkingRules && contents.source.isEmpty)
            fail("A template has no source: " + clauses.map(asString).mkString(", "))
          logged(rule.productPrefix, rule.arguments, Some(contents -> subst), clauses, made)
        }
      case Nil =>
        if (checkingRules) fail("A template is instantiated outside of a rule: " + clauses.map(asString).mkString(", "))
    }
    clauses
  }

  /** Records the open conjunction or disjunction `junction`, whose `rest` may be fresh. */
  private[unrolling] def declared(junction: OpenJunction[?]): Unit = {
    if (tracking && junction.assumedComplete == AssumedComplete.Always) {
      refutable += junction.completenessAssumption
    }
    leftOpen(junction.rest)
  }

  /** Records, when the rules are logged, that the Boolean `symbol` stands for something that the
    * unrolling defines only when it goes further, if ever: the `rest` of an open conjunction or
    * disjunction, which [[OpenJunction.link]] defines, `diverges`, the result of a typing, which
    * unrolling the typing defines, and the flag of an empty type parameter. Until then no rule
    * defines it, so that a checker that extends a model of the query to the fresh symbols may
    * interpret it as it likes. Certificates list those that a refutation leaves open (see
    * [[openSymbols]]). */
  private[unrolling] def leftOpen(symbol: Encoded): Unit =
    if (loggingRules) open += symbol

  /** The symbols that the unrolling may have left open (see [[leftOpen]]), in the order of their
    * creation. They are kept across scopes, as a symbol such as `diverges` is created once: a
    * certificate lists those that its script has and that none of its rules defines. */
  private val open = scala.collection.mutable.LinkedHashSet.empty[Encoded]

  def openSymbols: Seq[Encoded] = open.toSeq

  /** Whether `assumption` is the completeness of an open conjunction or disjunction that the
    * refutation checks may assume (see [[OpenJunctions.AssumedComplete]]). The rules are tracked
    * when this is asked. */
  def assumedComplete(assumption: Encoded): Boolean = refutable(assumption)

  /** Checks that `clause`, which the solver asserts for good, is built by a rule. */
  def checkAsserted(clause: Encoded): Unit =
    if (checkingRules && !built(clause)) fail("The solver asserts a clause that no rule built: " + asString(clause))

  /** Checks that the check that gave an unsatisfiable answer may refute the query: it assumed
    * `assumptions`, if it had no clauses of its own, and the query assumes `allowed`. */
  def checkRefutation(assumptions: Option[Iterable[Encoded]], allowed: Set[Encoded]): Unit =
    if (checkingRules) {
      checkInOrder()
      assumptions match {
        case None =>
          fail("An unsatisfiable answer comes from a check with clauses that only restrict its models")
        case Some(as) =>
          for (a <- as if !allowed(a) && !refutable(a)) {
            fail("An unsatisfiable answer relies on " + asString(a) + ", which refutations don't assume")
          }
      }
    }

  /** The symbols that `e` mentions, if the solver can tell. Where it can't, [[checkInOrder]] checks
    * nothing. */
  protected def constantsOf(e: Encoded): Option[Set[Encoded]] = None

  /** The conjuncts of `e`, or `e` itself if it is no conjunction. */
  protected def conjunctsOf(e: Encoded): Seq[Encoded] = Seq(e)

  /** A rule of kind `kind` that may introduce `symbol`, whose other arguments `parts` mention
    * `mentions`. For a [[Rule.Define]], `value` is its value when it has no guard; for an
    * [[Rule.Enables]] rule, `parts` is its blocker. */
  private[RuleChecker] case class Step(kind: String, symbol: Encoded, parts: Seq[Encoded],
                                       mentions: Set[Encoded], value: Option[Encoded])

  private def recordStep(rule: Rule): Unit = {
    def step(kind: String, symbol: Encoded, parts: Seq[Encoded], value: Option[Encoded] = None): Unit = {
      val ms = parts.map(constantsOf)
      if (ms.forall(_.isDefined)) steps += Step(kind, symbol, parts, ms.flatMap(_.get).toSet, value)
    }
    rule match {
      case Rule.Define(guard, literal, value) =>
        step("Define", literal, guard.toSeq :+ value, if (guard.isEmpty) Some(value) else None)
      case Rule.Hypothesis(literal, condition, fact) => step("Hypothesis", literal, Seq(condition, fact))
      case Rule.Root(start) => step("Root", start, Seq.empty)
      case Rule.Enables(blocker, target) => step("Enables", target, Seq(blocker))
      case Rule.Outside(start, element, _, sets, _) if sets.nonEmpty =>
        // a step only where the element is a symbol (see `ruleSteps` in `proofs/lean/Inox/Terms.lean`)
        if (constantsOf(element).contains(Set(element))) step("Outside", element, start +: sets)
      case _ =>
    }
  }

  /** The steps that the checker makes of the rules (see `ruleSteps` in
    * `proofs/lean/Inox/Terms.lean`): those of the [[Rule.Define]], [[Rule.Hypothesis]] and
    * [[Rule.Root]] rules, of the first [[Rule.Outside]] rule of each element, and of the first
    * [[Rule.Enables]] rule of each target that no other of these rules introduces and that doesn't
    * follow from a definition: one whose blocker has a [[Rule.Define]] without a guard of which the
    * target is a conjunct. The later ones are facts. */
  private def currentSteps: Seq[Step] = {
    val all = steps.toSeq
    val values: Map[Encoded, Encoded] = all.collect { case Step("Define", s, _, _, Some(v)) => s -> v }.toMap
    val introducing = all.filter(st => st.kind != "Enables" && st.kind != "Outside").map(_.symbol).toSet
    val seen = scala.collection.mutable.Set.empty[Encoded]
    all.filter { st =>
      if (st.kind == "Enables") {
        !introducing(st.symbol) &&
          !values.get(st.parts.head).exists(v => conjunctsOf(v).contains(st.symbol)) &&
          seen.add(st.symbol)
      } else if (st.kind == "Outside") {
        !introducing(st.symbol) && seen.add(st.symbol)
      } else true
    }
  }

  /** Checks `InOrder` (see `proofs/lean/Inox/Rules/Coverage/Introduced.lean`): that the symbols of
    * the steps have an order in which each comes after the symbols of the steps that the other
    * arguments of its step mention, that is, that the steps have no cycle. */
  def checkInOrder(): Unit = if (checkingRules) {
    val sts = currentSteps
    val bySymbol: Map[Encoded, Step] = sts.map(st => st.symbol -> st).toMap
    val succ: Map[Encoded, Seq[Encoded]] =
      sts.map(st => st.symbol -> st.mentions.toSeq.filter(bySymbol.contains)).toMap

    // Tarjan's strongly connected components, without recursion
    val index = scala.collection.mutable.Map.empty[Encoded, Int]
    val low = scala.collection.mutable.Map.empty[Encoded, Int]
    val onStack = scala.collection.mutable.Set.empty[Encoded]
    val stack = scala.collection.mutable.Stack.empty[Encoded]
    var next = 0
    val cycles = scala.collection.mutable.ListBuffer.empty[Seq[Encoded]]

    for (root <- sts.map(_.symbol) if !index.contains(root)) {
      val work = scala.collection.mutable.Stack.empty[(Encoded, Iterator[Encoded])]
      def visit(v: Encoded): Unit = {
        index(v) = next; low(v) = next; next += 1
        stack.push(v); onStack += v
        work.push(v -> succ(v).iterator)
      }
      visit(root)
      while (work.nonEmpty) {
        val (v, it) = work.top
        if (it.hasNext) {
          val w = it.next()
          if (!index.contains(w)) visit(w)
          else if (onStack(w)) low(v) = low(v) min index(w)
        } else {
          work.pop()
          if (work.nonEmpty) { val u = work.top._1; low(u) = low(u) min low(v) }
          if (low(v) == index(v)) {
            val comp = scala.collection.mutable.ListBuffer.empty[Encoded]
            var w: Encoded = v
            while ({ w = stack.pop(); onStack -= w; comp += w; w != v }) ()
            if (comp.size > 1 || succ(v).contains(v)) cycles += comp.toList
          }
        }
      }
    }

    if (cycles.nonEmpty) {
      def show(s: Encoded): String = {
        val st = bySymbol(s)
        s"${st.kind} ${asString(s)} <- " + st.parts.map(asString).mkString(", ")
      }
      fail(s"The fresh symbols have no order (InOrder): ${cycles.size} cycle(s), the first of " +
        s"${cycles.head.size} step(s): " + cycles.head.map(show).mkString("; "))
    }
  }
}
