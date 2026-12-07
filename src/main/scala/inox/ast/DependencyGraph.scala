/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package ast

import utils.Lazy
import utils.Graphs._

trait DependencyGraph extends CallGraph { self =>
  import trees._

  protected trait SortCollector extends Collector {
    override def traverse(tpe: Type): Unit = tpe match {
      case ADTType(id, _) =>
        register(id)
        super.traverse(tpe)
      case _ =>
        super.traverse(tpe)
    }

    override def traverse(expr: Expr): Unit = expr match {
      case ADT(id, _, _) =>
        register(symbols.getConstructor(id).sort)
        super.traverse(expr)
      case _ =>
        super.traverse(expr)
    }
  }
  // Used as a default implementation for the trait SortCollector
  protected class ConcreteSortCollector(override val trees: self.trees.type) extends SortCollector {
    def this() = this(self.trees)
  }

  protected def getSortCollector: Collector = new ConcreteSortCollector

  /** Collects every identifier a definition depends on in one walk: the functions it calls, as
    * [[getFunctionCollector]] does, and the sorts it uses, as [[getSortCollector]] does.
    *
    * A subclass that extends the function or sort collector must extend this collector alike.
    */
  protected trait DependencyCollector extends FunctionCollector with SortCollector
  // Used as a default implementation for the trait DependencyCollector
  protected class ConcreteDependencyCollector(override val trees: self.trees.type) extends DependencyCollector {
    def this() = this(self.trees)
  }

  protected def getDependencyCollector: Collector = new ConcreteDependencyCollector

  private def collectDependencies(fd: FunDef): Set[Identifier] = {
    val collector = getDependencyCollector
    collector.traverse(fd)
    collector.result
  }

  private def collectDependencies(sort: ADTSort): Set[Identifier] = {
    val collector = getDependencyCollector
    collector.traverse(sort)
    collector.result
  }

  protected def computeDependencyGraph: DiGraph[Identifier, SimpleEdge[Identifier]] = {
    var g = DiGraph[Identifier, SimpleEdge[Identifier]]()
    for ((_, fd) <- symbols.functions; id <- collectDependencies(fd)) {
      g += SimpleEdge(fd.id, id)
    }
    for ((_, sort) <- symbols.sorts; id <- collectDependencies(sort)) {
      g += SimpleEdge(sort.id, id)
    }
    g
  }

  @inline def dependencyGraph: DiGraph[Identifier, SimpleEdge[Identifier]] = _dependencyGraph.get
  private val _dependencyGraph: Lazy[DiGraph[Identifier, SimpleEdge[Identifier]]] = Lazy(computeDependencyGraph)

  def dependsOn(from: Identifier, to: Identifier): Boolean = {
    dependencyGraph.transitiveSucc(from) contains to
  }

  def dependencies(from: Identifier): Set[Identifier] = {
    dependencyGraph.transitiveSucc(from)
  }
}
