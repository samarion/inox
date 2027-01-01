/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package unrolling

import utils._
import inox.collections.*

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
  *  - these symbols, with the targets of [[Rule.Enables]] rules, the elements of [[Rule.Outside]]
  *    rules, the symbols that instances make and the counterexamples of quantifiers, have an order in
  *    which each comes after the symbols that the other arguments of its rule mention, but for those
  *    of the blockers of calls (see [[checkInOrder]]), where the solver gives the symbols of its terms
  *    (see [[constantsOf]]);
  *  - in groups, those of the symbols that each instance makes and those of each other rule on its
  *    own, in the order in which they are logged, no step mentions a symbol of a later group but
  *    for the blockers of calls, and no two groups have the same symbol (see
  *    [[checkGroupsInOrder]]), which [[ChainCheck]] reports and fails on where asked;
  *  - the facts of the rules that introduce no symbol follow, by unit propagation, from the steps
  *    of the rules before them (see [[checkChained]]), for the kinds that [[ChainCheck]] makes fail;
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

    /** The definitions of the symbols that the instances make, and the steps of the counterexamples of
      * quantifiers (see [[recordLocals]]). */
    private[RuleChecker] val locals = new IncrementalSeq[Step]

    /** The blockers at which a template is unfolded, such as the body of a function at a call, which the
      * checker may read as meaning that evaluation reaches their call rather than one of their blockers
      * (see [[checkChainedAtRefutation]]). */
    private[RuleChecker] val starts = new IncrementalSet[Encoded]

    /** What the typings that the unrolling instantiates are of, by their results: the symbols of the
      * value and of the closures of its type. */
    private[RuleChecker] val typeResults = new IncrementalMap[Encoded, Set[Encoded]]

    /** Unit propagation over the clauses of the rules that introduce symbols (see [[checkChained]]),
      * and over all the clauses that the rules built, which says more of what is missing. */
    private[RuleChecker] lazy val stepChains = new UnitChains[Encoded](e => shapeOf(e).getOrElse(Shape.Atom))
    private[RuleChecker] lazy val allChains = new UnitChains[Encoded](e => shapeOf(e).getOrElse(Shape.Atom))

    /** The targets of the [[Rule.Enables]] rules, and the plain definitions of the [[Rule.Define]]
      * rules, to tell the first [[Rule.Enables]] rule of a target from the later ones. */
    private[RuleChecker] val targets = new IncrementalSet[Encoded]
    private[RuleChecker] val plainDefs = new IncrementalMap[Encoded, Encoded]

    /** The blockers of the targets, in the order of their rules: those of the [[Rule.Enables]]
      * rules that don't follow from a definition, and those of the [[Rule.Dispatched]] rules, with
      * the `rest` of their dispatch, whose last `rest` is their target (see [[extendedSteps]]); the
      * next `rest` of each `rest` that a plain [[Rule.Define]] links; and the facts that are checked
      * again over all the steps when the solver refutes (see [[checkChainedAtRefutation]]). */
    private[RuleChecker] val blocks = new IncrementalSeq[(Encoded, Encoded, Boolean, Int)]
    private[RuleChecker] val rests = new IncrementalSet[Encoded]
    private[RuleChecker] val nextRest = new IncrementalMap[Encoded, Encoded]
    private[RuleChecker] val pending = new IncrementalSeq[(String, Encoded)]

    val incrementals: Seq[IncrementalState] =
      Seq(built, introduced, refutable, steps, locals, starts, typeResults, targets, plainDefs, stepChains, allChains,
        blocks, rests, nextRest, pending)
  }

  import ruleCheckerState._

  /** The rule applications in progress, innermost first, each with the clauses that the generator
    * gave for its instantiation. */
  private var instantiations: List[(Rule, scala.collection.mutable.ListBuffer[Encoded])] = Nil

  private def fail(msg: String): Nothing = throw new RuleCheckFailure(msg)

  /** The number of the last group of steps (see [[Step.group]]): the rule applications and the
    * instances, in the order in which the certificates log them. */
  private var groupCount = 0
  private def nextGroup(): Int = { groupCount += 1; groupCount }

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

      val group = nextGroup()
      recordStep(rule, group)
      checkChained(rule, clauses, rule match {
        case _: Rule.Unfold | _: Rule.Instance => generated.toSeq
        case _ => clauses
      }, group)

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
        if (checkingRules) {
          rule match {
            case Rule.Unfold(_, start, _, _) => starts += start
            case _ =>
          }
          recordLocals(rule, contents, subst, made, clauses)
        }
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

  /** Records what `typing`, which the unrolling instantiates, is of. */
  private[unrolling] def typed(typing: Typing): Unit = if (checkingRules) typing.instantiator match {
    case Constraint(result, closures, _, _, _, _) if !typeResults.contains(result) =>
      val es = typing.arg +: closures.map(_.encoded)
      typeResults += result -> es.flatMap(constantsOf(_).getOrElse(OrderedSet.empty)).toOrderedSet
    case _ =>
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
      checkChainedAtRefutation()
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

  /** The structure of `e` for unit propagation, if the solver can tell. Where it can't,
    * [[checkChained]] checks nothing. */
  protected def shapeOf(e: Encoded): Option[Shape[Encoded]] = None

  /** Checks `Chained` (see `proofs/lean/Inox/Rules/Coverage/Chains.lean`) for the facts of the rules
    * of [[ChainCheck.kinds]] that don't introduce a symbol: that unit propagation over the clauses
    * of the rules before it that introduce a symbol (those of [[Rule.Define]], [[Rule.Hypothesis]],
    * [[Rule.Root]], [[Rule.Outside]], [[Rule.SameLambda]], the [[Rule.Typed]] rules of open
    * typings and the first [[Rule.Enables]] rule of each target) makes a term both true and false
    * where the premise of the fact is true and its conclusion false. A later [[Rule.Enables]] rule
    * of a target is such a fact, but one whose blocker has a plain definition of which the target is
    * a conjunct follows from it (`clausesIT_derived`), and is not checked. The later blockers and
    * those of the [[Rule.Dispatched]] rules may be steps of the new reading ([[extendedSteps]]), so
    * that their facts are checked again at refutation ([[checkChainedAtRefutation]]). The kinds of
    * [[ChainCheck.failing]] fail on a fact that isn't chained; [[ChainCheck]] counts the others. */
  private def checkChained(rule: Rule, clauses: Clauses, all: Seq[Encoded], group: Int): Unit = if (shapeOf(trueT).isDefined) {
    val kind = rule.productPrefix
    val (isFact, isStep) = rule match {
      case Rule.Enables(blocker, target) =>
        val derived = plainDefs.get(blocker).exists(v => conjunctsOf(v).contains(target))
        val later = targets(target) || introduced.contains(target)
        targets += target
        // a later blocker that doesn't depend on the target joins its step (see `extendedSteps`)
        if (!derived) blocks += ((target, blocker, false, group))
        (later && !derived, !later && !derived)
      case Rule.Typed(blocker, typing) =>
        // the open result of a deferred typing is a symbol that the rule defines under its blocker
        val step = !introduced.contains(typing) && !targets(typing)
        if (step) recordTyped(typing, blocker, group)
        (!step, step)
      case Rule.Dispatched(blocker, dispatch) =>
        // the blocker enables the last `rest` of the dispatch (see `checkChainedAtRefutation`)
        blocks += ((dispatch.rest, blocker, true, group))
        rests += dispatch.rest
        (true, false)
      case _: Rule.Define | _: Rule.Hypothesis | _: Rule.Root | _: Rule.Outside | _: Rule.SameLambda =>
        (false, true)
      case _ => (ChainCheck.kinds(kind), false)
    }
    rule match {
      case Rule.Define(None, literal, value) =>
        plainDefs += literal -> value
        if (rests(literal)) {
          val next = shapeOf(value) match {
            case Some(Shape.Or(ops)) if ops.nonEmpty => ops.last
            case _ => value
          }
          nextRest += literal -> next
          rests += next
        }
      case _ =>
    }

    if (isFact) for (clause <- clauses) {
      val start = shapeOf(clause) match {
        case Some(Shape.Implies(premise, conclusion)) => Seq(premise -> true, conclusion -> false)
        case _ => Seq(clause -> false)
      }
      val bySteps = stepChains.clashes(start)
      val byAll = bySteps || allChains.clashes(start)
      val label = rule match {
        case Rule.Enables(_, target) => introduced.get(target) match {
          case Some(other) => s"Enables (of a target that a $other rule introduces)"
          case None => "Enables (a later blocker of a target)"
        }
        case Rule.Unreachable(_, under) =>
          // where Inox states it: the template of the query, of an axiom, of a counterexample, of a
          // typing or quotient formula, or a call whose ground arguments fail
          val in = instantiations.headOption.map(_._1) match {
            case Some(Rule.Instance(_, of)) => of match {
              case _: InstanceOf.Expression => "the query"
              case _: InstanceOf.OfAxiom => "an axiom"
              case _: InstanceOf.Counterexample => "a counterexample"
            }
            case Some(Rule.Unfold(template, _, _, _)) => "a " + template.getClass.getSimpleName
            case Some(other) => other.productPrefix
            case None => if (under.isEmpty) "a stuck ground call" else "no rule"
          }
          s"Unreachable (in $in)"
        case _ => kind
      }
      ChainCheck.record(label, bySteps, byAll, asString(clause))
      if (!bySteps) pending += label -> clause
      // a later blocker may join the step of its target, and that of a dispatch enables its target
      val atRefutation = rule.productPrefix == "Dispatched" ||
        (rule.productPrefix == "Enables" && !introduced.contains(rule.asInstanceOf[Rule.Enables].target))
      if (!bySteps && ChainCheck.failing(kind) && !atRefutation) {
        fail(s"The fact of a $kind rule follows from no chain of the steps before it (Chained): " + asString(clause))
      }
    }

    if (isStep) clauses.foreach(stepChains.add)
    all.foreach(allChains.add)
  }

  private def recordTyped(typing: Encoded, blocker: Encoded, group: Int): Unit =
    for (ms <- constantsOf(blocker)) steps += Step("Typed", typing, Seq(blocker), ms, None, group = group)

  /** The last `rest` of the dispatch whose first `rest` is `rest`: the plain [[Rule.Define]] rules
    * that link the dispatch define each `rest` as the new operands and the next `rest`. */
  private def lastRest(rest: Encoded): Encoded = {
    var r = rest
    val seen = scala.collection.mutable.LinkedHashSet.empty[Encoded]
    while (seen.add(r) && nextRest.contains(r)) r = nextRest(r)
    r
  }

  /** The steps of the new reading (see `RuleAcc.steps` in `proofs/lean/Inox/Terms.lean`), with the
    * blockers that join the step of their target, as `(target, blocker)`. They are the steps of
    * [[currentSteps]] but for the [[Rule.Enables]] rules, the [[Rule.Typed]] rules of open typings,
    * and the steps of the targets that no other step introduces, of their blockers ([[blocks]]):
    * the first one, and the later ones that don't depend on the target, over the steps and all
    * the blockers of the other targets. With all of them, a step that joins makes no cycle. */
  private def extendedSteps: (Seq[Step], Set[(Encoded, Encoded)]) = {
    val base = currentSteps.filter(_.kind != "Enables") ++ steps.toSeq.filter(_.kind == "Typed")
    val taken = base.map(_.symbol).toOrderedSet
    val byTarget = MutableOrderedMap.empty[Encoded, Vector[(Encoded, Int)]]
    for ((symbol, blocker, dispatch, group) <- blocks.toSeq) {
      val target = if (dispatch) lastRest(symbol) else symbol
      if (!taken(target) && !(dispatch && introduced.contains(target))) {
        byTarget(target) = byTarget.getOrElse(target, Vector.empty) :+ (blocker -> group)
      }
    }
    val succ = MutableOrderedMap.empty[Encoded, Set[Encoded]]
    def mention(s: Encoded, ms: Set[Encoded]): Unit = succ(s) = succ.getOrElse(s, OrderedSet.empty) ++ ms
    for (st <- base) mention(st.symbol, st.mentions)
    for ((target, bs) <- byTarget; (b, _) <- bs) mention(target, constantsOf(b).getOrElse(OrderedSet.empty))
    def dependsOn(blocker: Encoded, target: Encoded): Boolean = constantsOf(blocker) match {
      case None => true
      case Some(start) =>
        val seen = scala.collection.mutable.LinkedHashSet.empty[Encoded]
        val work = scala.collection.mutable.Stack.from(start)
        var found = false
        while (work.nonEmpty && !found) {
          val s = work.pop()
          if (s == target) found = true
          else if (seen.add(s)) work.pushAll(succ.getOrElse(s, OrderedSet.empty))
        }
        found
    }
    val joined = scala.collection.mutable.LinkedHashSet.empty[(Encoded, Encoded)]
    val enabling = byTarget.toSeq.flatMap { case (target, bs) =>
      bs.zipWithIndex.flatMap { case ((b, group), k) =>
        val joins = k == 0 || !dependsOn(b, target)
        if (joins) joined += target -> b
        if (joins) constantsOf(b).map(ms => Step("Enables", target, Seq(b), ms, None, group = group)) else None
      }
    }
    (base ++ enabling, joined.toOrderedSet)
  }

  /** Checks again, over all the steps of the new reading that the solver has when it refutes
    * ([[extendedSteps]]), the facts that the steps before them don't chain, and the order of these
    * steps (see [[checkInOrder]]). [[ChainCheck]] counts both. */
  private def checkChainedAtRefutation(): Unit = if (shapeOf(trueT).isDefined && ChainCheck.active) {
    val (sts, joined) = extendedSteps
    val facts = pending.toSeq.filter { case (_, c) => ChainCheck.unseen(c.asInstanceOf[AnyRef]) }
    if (facts.nonEmpty) {
      stepChains.push()
      try {
        for ((target, blocker) <- joined) stepChains.add(mkImplies(blocker, target))
        // what the steps of the targets mean (`OnlyChained`, see
        // `proofs/lean/Inox/Rules/Coverage/EnablesChained.lean`): a target holds only where one of
        // the blockers of its step does, but for a start of an instance, which may mean its call
        for ((target, bs) <- joined.toSeq.orderedGroupMap(_._1)(_._2) if !starts(target)) {
          stepChains.add(mkImplies(target, mkOr(bs.toSeq*)))
        }
        for ((label, clause) <- facts) {
          val start = shapeOf(clause) match {
            case Some(Shape.Implies(premise, conclusion)) => Seq(premise -> true, conclusion -> false)
            case _ => Seq(clause -> false)
          }
          val chained = stepChains.clashes(start)
          // the later blockers of the starts of instances apart, which may mean their calls
          val shown = shapeOf(clause) match {
            case Some(Shape.Implies(_, target)) if label.startsWith("Enables") =>
              label + (if (starts(target)) ", a start" else ", another target")
            case _ => label
          }
          ChainCheck.recordAtRefutation(shown, chained, clause.asInstanceOf[AnyRef], asString(clause))
          if (!chained && ChainCheck.failing(label.takeWhile(_ != ' '))) {
            fail(s"The fact of a $label rule follows from no chain of the steps (Chained): " + asString(clause))
          }
        }
      } finally stepChains.pop()
    }
    val (all, cycles, left) = orderOf(sts)
    checkGroupsInOrder(all, left.isEmpty)
    checkStepLevels(all, left)
    ChainCheck.recordOrder(all.size, cycles.size, left.size, (left ++ cycles).headOption.map(showCycle(all, _)))
    if (cycles.nonEmpty) for ((kind, part, st) <- cutConjuncts(all, cycles)) {
      ChainCheck.recordCut(kind, asString(part) + " of " + asString(st.symbol) + " <- " + asString(st.parts.head))
    }
    for (cycle <- cycles) {
      val breaks = monoBreaks(all, cycle)
      // a block with a start of a template is one that the checker cuts (`cutLoops`)
      val where = if (cycle.exists(starts(_))) ", with a start" else ", without a start"
      ChainCheck.recordMono(where +: breaks.map(_._1 + where), showCycle(all, cycle))
      // the checker cuts a block with a start instead (`cutLoops`)
      if (breaks.nonEmpty && !cycle.exists(starts(_)) && ChainCheck.failing("Mono")) {
        fail(s"A block of steps is not monotone in its symbols (blockMonoB), at ${breaks.head._1}: " + showCycle(all, cycle))
      }
    }
  }

  /** The steps of the block of symbols `cycle` that aren't monotone in them, as `blockMonoB` of
    * `proofs/lean/Inox/Rules/Blocks.lean` checks it, each with its kind: a [[Rule.Define]] is
    * monotone in them where its value is and its guard is antitone, an [[Rule.Enables]] step where
    * its blocker is, but for a start of a template, which may mean its call, and steps of other
    * kinds never are. A symbol of the block is monotone in them, and other terms where they mention
    * none of them. */
  private def monoBreaks(all: Seq[Step], cycle: Seq[Encoded]): Seq[(String, Step)] = {
    val in = cycle.toOrderedSet
    def none(e: Encoded): Boolean = !constantsOf(e).exists(_.exists(in))
    def pos(e: Encoded): Boolean = if (in(e)) true else shapeOf(e) match {
      case Some(Shape.Not(x)) => neg(x)
      case Some(Shape.And(xs)) => xs.forall(pos)
      case Some(Shape.Or(xs)) => xs.forall(pos)
      case Some(Shape.Implies(p, q)) => neg(p) && pos(q)
      case Some(Shape.Ite(c, t, f)) => none(c) && pos(t) && pos(f)
      case _ => none(e)
    }
    def neg(e: Encoded): Boolean = if (in(e)) false else shapeOf(e) match {
      case Some(Shape.Not(x)) => pos(x)
      case Some(Shape.And(xs)) => xs.forall(neg)
      case Some(Shape.Or(xs)) => xs.forall(neg)
      case Some(Shape.Implies(p, q)) => pos(p) && neg(q)
      case Some(Shape.Ite(c, t, f)) => none(c) && neg(t) && neg(f)
      case _ => none(e)
    }
    for {
      st <- all if in(st.symbol)
      kind <- (st.kind, st.parts) match {
        case ("Enables", _) if starts(st.symbol) => None
        case ("Enables", bs) => if (bs.forall(pos)) None else Some("Enables, a blocker")
        case ("Define" | "Local", Seq(v)) => if (pos(v)) None else Some(st.kind + ", its value")
        case ("Define" | "Local", Seq(g, v)) =>
          if (!neg(g)) Some(st.kind + ", its guard") else if (!pos(v)) Some(st.kind + ", its value") else None
        case (k, _) => Some(k)
      }
    } yield (kind, st)
  }

  /** The conjuncts that the checker leaves out of the blockers of the targets that start a template
    * and are in a loop (`cutLoops` in `proofs/lean/Inox/Rules/Arrange.lean`): the operands of the
    * blocker, or of the plain definition of an operand, that mention a symbol of a loop, each with
    * its kind ([[cutKind]]) and its step. */
  private def cutConjuncts(all: Seq[Step], cycles: Seq[Seq[Encoded]]): Seq[(String, Encoded, Step)] = {
    val loops = cycles.flatten.toOrderedSet
    def operands(e: Encoded): Seq[Encoded] = shapeOf(e) match {
      case Some(Shape.And(xs)) => xs.flatMap(operands)
      case _ => Seq(e)
    }
    for {
      st <- all if st.kind == "Enables" && starts(st.symbol) && loops(st.symbol)
      part <- operands(st.parts.head).flatMap(x => plainDefs.get(x).map(operands).getOrElse(Seq(x)))
      if constantsOf(part).exists(_.exists(loops))
    } yield (cutKind(part), part, st)
  }

  /** What a conjunct left out of a blocker is: the literal `b_free` that a function differs from the
    * lambdas, the literal `differ` of a comparison of two functions, or something else. */
  private def cutKind(part: Encoded): String = {
    val name = asString(part).takeWhile(c => c != '$' && c != '!')
    if (constantsOf(part).contains(OrderedSet(part)) && (name == "b_free" || name == "differ")) name
    else if (constantsOf(part).contains(OrderedSet(part))) s"other symbol ($name)"
    else "other term"
  }

  /** The conjuncts of `e`, or `e` itself if it is no conjunction. */
  protected def conjunctsOf(e: Encoded): Seq[Encoded] = Seq(e)

  /** Whether the symbol `e` is a proposition, if the solver can tell. */
  protected def isProposition(e: Encoded): Option[Boolean] = None

  /** A rule of kind `kind` that may introduce `symbol`, whose other arguments `parts` mention
    * `mentions`. For a [[Rule.Define]], `value` is its value when it has no guard; for an
    * [[Rule.Enables]] rule, `parts` is its blocker. The counterexample of a quantifier is chosen for
    * all the values of `bound`, itself and the ones of the same quantifier after it. `group` is the
    * number of the rule application, or of the instance that made the symbol, in the order in which
    * they are logged (see [[checkGroupsInOrder]]). */
  private[RuleChecker] case class Step(kind: String, symbol: Encoded, parts: Seq[Encoded],
                                       mentions: Set[Encoded], value: Option[Encoded],
                                       bound: Set[Encoded] = OrderedSet.empty, group: Int = 0)

  /** Records the definitions of the symbols `made` that the instance of `contents` by `rule` makes:
    * those that its clauses `clauses` define, each with the symbols of its values and of their guards,
    * and its lambdas, with those of what they capture. The counterexample of a quantifier comes after
    * the symbols that the instance at it mentions, and after the ones before it. */
  private def recordLocals(rule: Rule, contents: TemplateContents, subst: Map[Encoded, Encoded],
                           made: Seq[Encoded], clauses: Clauses): Unit = if (shapeOf(trueT).isDefined) {
    // the parts of a collection are picked, and an equation of one says what it is made of
    val picked = contents.exprVars.collect { case (v, e) if decompositionParts(v) => subst.getOrElse(e, e) }.toOrderedSet
    val fresh = made.toOrderedSet -- picked
    def mentions(es: Seq[Encoded]): Set[Encoded] = es.flatMap(constantsOf(_).getOrElse(OrderedSet.empty)).toOrderedSet
    val group = nextGroup()
    // An equation that mentions picked parts, such as `c == {e} ++ r` where the set `c` isn't empty, is
    // what they are picked by, and no definition of the collection: that is the definition of the
    // instance that makes it, such as the call of an uninterpreted function. Its emptiness is read of
    // that definition, so that taking the equation as one would make a loop of the collection with
    // the blocker of its decomposition.
    def picks(e: Encoded): Boolean = constantsOf(e).exists(_.exists(picked))
    // An equation whose other side mentions the symbol, such as `x == (x + y) - y` of a lemma, is a fact, as
    // `freshB` of `proofs/lean/Inox/Terms.lean` reads it.
    def defines(s: Encoded, e: Encoded): Boolean = fresh(s) && !picks(e) && !constantsOf(e).exists(_.contains(s))

    val defined = clauses.flatMap { clause =>
      val (guard, body) = shapeOf(clause) match {
        case Some(Shape.Implies(g, b)) => (Seq(g), b)
        case _ => (Seq.empty, clause)
      }
      shapeOf(body) match {
        case Some(Shape.Equals(l, r)) if defines(l, r) => Some((l, guard, r))
        case Some(Shape.Equals(l, r)) if defines(r, l) => Some((r, guard, l))
        case _ => None
      }
    }
    for ((symbol, guard, value) <- defined) {
      locals += Step("Local", symbol, guard :+ value, mentions(guard :+ value), None, group = group)
    }

    val lambdas = contents.lambdas.filter(l => subst.get(l.ids._2).exists(fresh))
    if (lambdas.nonEmpty) {
      val substituter = mkSubstituter(subst)
      for (l <- lambdas) {
        val captured = l.closures.map(c => substituter(c._2))
        locals += Step("Lambda", subst(l.ids._2), captured, mentions(captured), None, group = group)
      }
    }

    rule match {
      case Rule.Instance(_, InstanceOf.Counterexample(skolems, _)) =>
        // the first symbol that the instance makes is its literal
        val values = defined.collect { case (symbol, _, value) if made.headOption.contains(symbol) => value }
        for ((skolem, i) <- skolems.zipWithIndex) {
          locals += Step("Counterexample", skolem, values, mentions(values), None, skolems.drop(i).toOrderedSet, group)
        }
      case _ =>
    }
  }

  private def recordStep(rule: Rule, group: Int): Unit = {
    def step(kind: String, symbol: Encoded, parts: Seq[Encoded], value: Option[Encoded] = None): Unit = {
      val ms = parts.map(constantsOf)
      if (ms.forall(_.isDefined)) steps += Step(kind, symbol, parts, ms.flatMap(_.get).toOrderedSet, value, group = group)
    }
    rule match {
      case Rule.Define(guard, literal, value) =>
        step("Define", literal, guard.toSeq :+ value, if (guard.isEmpty) Some(value) else None)
      case Rule.Hypothesis(literal, condition, fact) => step("Hypothesis", literal, Seq(condition, fact))
      case Rule.Root(start) => step("Root", start, Seq.empty)
      case Rule.Enables(blocker, target) => step("Enables", target, Seq(blocker))
      case Rule.Outside(start, element, _, sets, _) if sets.nonEmpty =>
        // a step only where the element is a symbol (see `ruleSteps` in `proofs/lean/Inox/Terms.lean`)
        if (constantsOf(element).contains(OrderedSet(element))) step("Outside", element, start +: sets)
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
    val all = steps.toSeq.filter(_.kind != "Typed")
    val values: Map[Encoded, Encoded] = all.collect { case Step("Define", s, _, _, Some(v), _, _) => s -> v }.toOrderedMap
    val introducing = all.filter(st => st.kind != "Enables" && st.kind != "Outside").map(_.symbol).toOrderedSet
    val seen = scala.collection.mutable.LinkedHashSet.empty[Encoded]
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

  /** Checks that the symbols of the steps have an order in which each comes after the symbols of the
    * steps that the other arguments of its step mention: `InOrder` of
    * `proofs/lean/Inox/Rules/Coverage/Introduced.lean`, or, where the steps depend on each other,
    * `LoopsCut` of `proofs/lean/Inox/Rules/Coverage/Loops.lean`, which leaves out what the blockers
    * mention of the targets at which a template is unfolded. Such a target means that its call
    * evaluates, whatever its blockers are. A lambda whose body is unfolded may so be equal to a
    * function because the function has to differ from the other lambdas.
    *
    * The steps are those of the rules, of the symbols that the instances make, and of the
    * counterexamples of quantifiers. */
  def checkInOrder(): Unit = if (checkingRules) {
    val (all, _, left) = orderOf(currentSteps)
    if (left.nonEmpty) {
      fail(s"The fresh symbols have no order (LoopsCut): ${left.size} cycle(s), the first of " +
        s"${left.head.size} step(s): " + showCycle(all, left.head))
    }
  }

  /** Checks `groupsInOrderB` of `proofs/lean/Inox/Rules/Coverage/GeneratorBridge.lean` of the steps
    * `all` (see [[orderOf]]), in groups: the steps of the symbols that an instance makes, and each step
    * of a rule on its own, in the order in which they are logged. The blockers of a target make one
    * step, in the group of its first one. No step of a group mentions a symbol of a later group, but
    * for the [[Rule.Enables]] steps of the targets at which a template is unfolded (`Cut`), and no
    * two groups have steps of the same symbol. [[ChainCheck]] counts the steps that break it, and
    * fails on them where `Groups` is one of [[ChainCheck.failing]]. It also reports the groups that
    * have no order at all, in which each comes after the groups of the symbols that it mentions, and
    * whether the steps `all` have one (`stepsOrdered`, see [[orderOf]]). */
  private def checkGroupsInOrder(all: Seq[Step], stepsOrdered: Boolean): Unit = {
    val firstEnables = all.filter(_.kind == "Enables").orderedGroupBy(_.symbol).view.mapValues(_.map(_.group).min).toOrderedMap
    val sts = all.map(st => if (st.kind == "Enables") st.copy(group = firstEnables(st.symbol)) else st)
    val bySymbol = sts.orderedGroupBy(_.symbol)
    def show(st: Step): String = s"${st.kind} ${asString(st.symbol)} (group ${st.group})"
    val twice = for {
      (s, ss) <- bySymbol.toSeq if ss.map(_.group).distinct.size > 1
    } yield ("introduced twice: " + ss.map(_.kind).distinct.mkString(", "),
      ss.map(show).mkString("; "))
    val later = for {
      st <- sts if !(st.kind == "Enables" && starts(st.symbol))
      m <- st.mentions.toSeq if m != st.symbol
      other <- bySymbol.get(m).toSeq.flatMap(_.find(_.group > st.group))
    } yield (s"${st.kind} mentions a later ${other.kind}",
      show(st) + " <- " + st.parts.map(asString).mkString(", ") + " mentions " + show(other))
    val breaks = twice ++ later
    // whether the groups have an order at all, in which each comes after those that its steps mention
    val before = MutableOrderedMap.empty[Int, Set[Int]]
    for {
      st <- sts if !(st.kind == "Enables" && starts(st.symbol))
      m <- st.mentions.toSeq if m != st.symbol
      other <- bySymbol.get(m).toSeq.flatten if other.group != st.group
    } before(st.group) = before.getOrElse(st.group, OrderedSet.empty) + other.group
    val unordered = {
      var left = sts.map(_.group).toOrderedSet
      var changed = true
      while (changed) {
        val ready = left.filter(g => !before.getOrElse(g, OrderedSet.empty).exists(left))
        changed = ready.nonEmpty
        left = left -- ready
      }
      left
    }
    val loop = sts.filter(st => unordered(st.group)).take(20).map(st =>
      show(st) + " <- " + st.parts.map(asString).mkString(", ")).mkString("; ")
    ChainCheck.recordGroups(sts.map(_.group).distinct.size, breaks, twice.nonEmpty, unordered.size, stepsOrdered,
      if (unordered.isEmpty) None else Some(loop))
    if (breaks.nonEmpty && ChainCheck.failing("Groups")) {
      fail(s"The groups of steps are not in order (groupsInOrderB), ${breaks.head._1}: ${breaks.head._2}")
    }
  }

  /** Checks `stepsInOrderB` and `stepsLeveledB` of `proofs/lean/Inox/Rules/Coverage/GeneratorLeveled.lean`
    * of the steps `all` (see [[orderOf]]), read as the checker reads them: the lambdas are no steps, nor
    * the definitions of their symbols or of the symbols of the rules, the blockers of a target make
    * one step, the same step twice is one, and a value that isn't a proposition and that its definition
    * defines under a guard is defined without it (as [[orderOf]] reads it).
    *
    * `stepsInOrderB`: rounds that each take the steps that mention the symbol of no other step of the
    * rest, or are [[Rule.Enables]] steps of the targets at which a template is unfolded (`Cut`), take
    * them all, and no two steps have the same symbol. `stepsLeveledB`: the rounds of `stepLevels`,
    * which take a block of steps, of the smallest reach, where no step is ready, give levels at which
    * each step that isn't cut mentions no symbol of a higher level, and where it mentions another
    * one of its own level, it introduces a Boolean and mentions those of its level only positively
    * (`posStepB`). [[ChainCheck]] reports both, and fails on them where `Steps` or `Levels` is one of
    * [[ChainCheck.failing]]. */
  private def checkStepLevels(all: Seq[Step], left: Seq[Seq[Encoded]]): Unit = {
    def cut(st: Step): Boolean = st.kind == "Enables" && starts(st.symbol)
    def unguardedDef(st: Step): Step = st match {
      case Step("Define" | "Local", s, Seq(_, value), _, _, _, _) if isProposition(s).contains(false) =>
        st.copy(parts = Seq(value), mentions = constantsOf(value).getOrElse(OrderedSet.empty))
      case _ => st
    }
    // the steps as `addDefinitions` of `proofs/lean/Inox/Terms.lean` reads them: the lambdas are
    // equations of the input rather than steps, so that the definitions of their symbols are facts, as
    // are those of the symbols that a rule introduces
    val lambdas = all.filter(_.kind == "Lambda").map(_.symbol).toOrderedSet
    // (and, as `RuleAcc.typed` and `RuleAcc.inst` read them, the clauses of typings and instances are
    // steps only where no rule introduces their symbol, nor an earlier one of these)
    val byRules = all.filter(st => Set("Define", "Hypothesis", "Root", "Enables", "Outside")(st.kind)).map(_.symbol).toOrderedSet
    val read = {
      val kept = all.filter(st => st.kind != "Lambda" && !(st.kind == "Local" && lambdas(st.symbol)) &&
        !((st.kind == "Local" || st.kind == "Typed") && byRules(st.symbol)))
      val first = kept.filter(st => st.kind == "Local" || st.kind == "Typed").groupBy(_.symbol)
        .view.mapValues(ss => ss.minBy(_.group).group).toMap
      kept.filter(st => !(st.kind == "Local" || st.kind == "Typed") || first(st.symbol) == st.group)
    }
    val (enables, others) = read.partition(_.kind == "Enables")
    val sts: IndexedSeq[Step] = (others.map(unguardedDef).distinctBy(st => (st.kind, st.symbol, st.parts)) ++
      enables.orderedGroupBy(_.symbol).toSeq.map { case (_, ss) =>
        ss.head.copy(parts = ss.flatMap(_.parts).distinct, mentions = ss.flatMap(_.mentions).toOrderedSet)
      }).toIndexedSeq
    def show(st: Step): String =
      s"${st.kind}${if (cut(st)) " (cut)" else ""} ${asString(st.symbol)} <- " + st.parts.map(asString).mkString(", ")

    // `stepsInOrderB`
    var rest = sts.indices.toOrderedSet
    var changed = true
    while (changed) {
      val ready = rest.filter(i => cut(sts(i)) || !rest.exists(j => sts(j).symbol != sts(i).symbol && sts(i).mentions(sts(j).symbol)))
      changed = ready.nonEmpty
      rest = rest -- ready
    }
    val twice = sts.orderedGroupBy(_.symbol).toSeq.collect { case (_, ss) if ss.size > 1 => ss.map(show).mkString("; ") }
    val loop = if (left.isEmpty) None else Some {
      val smallest = left.minBy(_.size)
      s"${smallest.size} symbol(s): " + smallest.flatMap(s => sts.filter(_.symbol == s)).map(show).mkString("; ")
    }
    ChainCheck.recordSteps(sts.size, rest.size, twice, left.size, loop)
    if ((rest.nonEmpty || twice.nonEmpty) && ChainCheck.failing("Steps")) {
      fail(s"The steps are not in order (stepsInOrderB): ${rest.size} left" +
        twice.headOption.map(", twice: " + _).getOrElse("") + loop.map(": " + _).getOrElse(""))
    }

    // `stepsLeveledB`: the levels in rounds (`stepLevels`)
    val edges: IndexedSeq[Seq[Int]] = sts.map { st =>
      if (cut(st)) Seq.empty else sts.indices.filter(j => sts(j).symbol != st.symbol && st.mentions(sts(j).symbol))
    }
    def reach(rem: Set[Int], from: Int): Seq[Int] = {
      val seen = scala.collection.mutable.LinkedHashSet(from)
      var frontier = Seq(from)
      while (frontier.nonEmpty) {
        frontier = frontier.flatMap(edges).filter(j => rem(j) && seen.add(j)).distinct
      }
      seen.toSeq
    }
    val level = scala.collection.mutable.ArrayBuffer.fill(sts.size)(0)
    var rem: Seq[Int] = sts.indices
    var lvl = 0
    while (rem.nonEmpty) {
      val remSet = rem.toSet
      val ready = rem.filter(i => !edges(i).exists(remSet))
      val blk = if (ready.nonEmpty) ready else {
        val x = rem.head
        val best = reach(remSet, x).foldLeft(x)((b, z) => if (reach(remSet, z).size < reach(remSet, b).size) z else b)
        reach(remSet, best)
      }
      for (i <- blk) level(i) = lvl
      val blkSet = blk.toSet
      rem = rem.filterNot(blkSet)
      lvl += 1
    }
    // the level of a symbol is that of its first step in the rounds
    val rank: Map[Encoded, Int] = sts.indices.sortBy(level).foldLeft(Map.empty[Encoded, Int]) { (m, i) =>
      if (m.contains(sts(i).symbol)) m else m + (sts(i).symbol -> level(i))
    }
    def levelOf(s: Encoded): Set[Encoded] = sts.map(_.symbol).filter(s2 => rank(s2) == rank(s)).toSet
    def noneIn(cs: Set[Encoded], e: Encoded): Boolean = constantsOf(e).exists(ms => !ms.exists(cs))
    def posTerm(cs: Set[Encoded], e: Encoded): Boolean = shapeOf(e) match {
      case Some(Shape.And(xs)) => noneIn(cs, e) || xs.forall(posTerm(cs, _))
      case Some(Shape.Or(xs)) => noneIn(cs, e) || xs.forall(posTerm(cs, _))
      case _ if constantsOf(e).contains(OrderedSet(e)) => isProposition(e).contains(true) || noneIn(cs, e)
      case _ => noneIn(cs, e)
    }
    def posStep(cs: Set[Encoded], st: Step): Boolean = (st.kind, st.parts) match {
      case ("Define" | "Local", Seq(v)) => posTerm(cs, v)
      case ("Define" | "Local", Seq(g, v)) => noneIn(cs, g) && posTerm(cs, v)
      case ("Enables", bs) => bs.forall(posTerm(cs, _))
      case _ => false
    }
    val failures = for {
      st <- sts if !cut(st)
      s2 <- st.mentions.toSeq if s2 != st.symbol && rank.contains(s2)
      why <- {
        val (r, r2) = (rank(st.symbol), rank(s2))
        if (r2 > r) Some("mentions a higher level")
        else if (r2 < r) None
        else if (!isProposition(st.symbol).contains(true)) Some(s"${st.kind} of a non-Boolean in a block")
        else if (!posStep(levelOf(st.symbol), st)) Some(s"${st.kind} not positive in its block")
        else None
      }
    } yield (why, st, s2)
    val sample = if (failures.isEmpty) None else Some {
      val (why, st, s2) = failures.minBy { case (_, st, _) => levelOf(st.symbol).size }
      val block = levelOf(st.symbol)
      s"$why: ${show(st)} mentions ${asString(s2)}; its block of ${block.size} symbol(s): " +
        sts.filter(x => block(x.symbol)).map(show).mkString("; ")
    }
    ChainCheck.recordLevels(lvl, sts.count(st => levelOf(st.symbol).size > 1), failures.map(_._1), sample)
    if (failures.nonEmpty && ChainCheck.failing("Levels")) {
      fail("The steps have no levels (stepsLeveledB), " + sample.get)
    }
  }

  /** The steps `sts` of the rules with those of the instances (see [[recordLocals]]), their cycles,
    * and those that remain without what the blockers of the targets that start a template mention. */
  private def orderOf(sts: Seq[Step]): (Seq[Step], Seq[Seq[Encoded]], Seq[Seq[Encoded]]) = {
    val byRules = sts.map(_.symbol).toOrderedSet
    // The shapes of the terms say which symbols the instances define, where they define them once (`once`
    // of `addDefinitions` in `proofs/lean/Inox/Terms.lean`): a symbol with two equations, such as a value
    // that a let binds and that a lemma then says is equal to another one, has no definition.
    val instanceSteps = {
      val own = locals.toSeq.filterNot(st => byRules(st.symbol))
      val twice = own.filter(_.kind == "Local").orderedGroupBy(_.symbol)
        .collect { case (s, defs) if defs.map(_.parts).distinct.size > 1 => s }.toOrderedSet
      own.filterNot(st => st.kind == "Local" && twice(st.symbol))
    }
    val all = if (shapeOf(trueT).isEmpty) sts else inlined(sts ++ instanceSteps)
    val cycles = cyclesOf(all)
    // A value that isn't a proposition and that its one definition `g ==> x == rhs` defines under a guard has
    // the value of `rhs` whether or not `g` holds (`Step.define_guarded_of_define` in
    // `proofs/lean/Inox/Extend.lean`), so that `firstArranged` of `proofs/lean/Inox/Rules/Arrange.lean`
    // reads it as `x == rhs` in a loop (`cyclicReps`), such as the result of a call that the solver merges
    // from the branches of a conditional, under the disjunction of the paths to the call, where some of
    // these read the result.
    def unguarded(st: Step): Step = st match {
      case Step("Define" | "Local", s, Seq(_, value), _, _, _, _) if isProposition(s).contains(false) =>
        st.copy(mentions = constantsOf(value).getOrElse(OrderedSet.empty))
      case _ => st
    }
    val left = if (cycles.isEmpty) cycles else cyclesOf(all.map { st =>
      if (st.kind == "Enables" && starts(st.symbol)) st.copy(mentions = OrderedSet.empty) else unguarded(st)
    })
    (all, cycles, left)
  }

  private def showCycle(sts: Seq[Step], cycle: Seq[Encoded]): String =
    cycle.flatMap(s => sts.filter(_.symbol == s)).map { st =>
      s"${st.kind} ${asString(st.symbol)} <- " + st.parts.map(asString).mkString(", ")
    }.mkString("; ")

  /** The steps `sts`, where the instance at each counterexample is read with the definitions of the
    * symbols that it mentions in place, as the checker reads it (`closeAll` and `closeDefs` in
    * `proofs/lean/Inox/Terms.lean`): those of its own body mention the counterexample. A typing
    * means that its value has its type, whatever the unrolling defines it as. */
  private def inlined(sts: Seq[Step]): Seq[Step] = {
    val definitions = sts.filter(st => st.kind == "Define" || st.kind == "Local" || st.kind == "Lambda")
      .orderedGroupBy(_.symbol).view.mapValues(_.flatMap(_.mentions).toOrderedSet).toOrderedMap
    sts.map { st => if (st.kind != "Counterexample") st else {
      val seen = scala.collection.mutable.LinkedHashSet.empty[Encoded]
      val work = scala.collection.mutable.Stack.from(st.mentions)
      var mentions: Set[Encoded] = OrderedSet.empty
      while (work.nonEmpty) {
        val s = work.pop()
        if (seen.add(s)) typeResults.get(s).orElse(definitions.get(s)) match {
          case Some(ms) => work.pushAll(ms)
          case None => mentions += s
        }
      }
      // the counterexamples of the same quantifier that come after this one are bound in its instance
      st.copy(mentions = mentions -- st.bound)
    }}
  }

  /** The cycles of the steps `sts`, where each depends on the symbols of the steps that the other
    * arguments of its step mention, and the steps of a symbol are taken together. */
  private def cyclesOf(sts: Seq[Step]): List[Seq[Encoded]] = {
    val symbols = sts.map(_.symbol).distinct
    val known = symbols.toOrderedSet
    val succ: Map[Encoded, Seq[Encoded]] =
      sts.orderedGroupBy(_.symbol).view.mapValues(_.flatMap(_.mentions).distinct.filter(known)).toOrderedMap

    // Tarjan's strongly connected components, without recursion
    val index = MutableOrderedMap.empty[Encoded, Int]
    val low = MutableOrderedMap.empty[Encoded, Int]
    val onStack = scala.collection.mutable.LinkedHashSet.empty[Encoded]
    val stack = scala.collection.mutable.Stack.empty[Encoded]
    var next = 0
    val cycles = scala.collection.mutable.ListBuffer.empty[Seq[Encoded]]

    for (root <- symbols if !index.contains(root)) {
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

    cycles.toList
  }
}
