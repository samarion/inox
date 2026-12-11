/* Copyright 2009-2026 EPFL, Lausanne */

package z3.scala

/** Wraps the ASTs and sorts that Inox builds with Z3's own API (`com.microsoft.z3.Native`) for the
  * theories that ScalaZ3 doesn't cover, such as floating point.
  *
  * ScalaZ3's wrappers can only be created from its own package, so this object is declared there.
  * Its file stays with the other native Z3 sources, which the Scala Native build leaves out. Like
  * those that ScalaZ3 creates, the wrappers are reference counted by their context.
  */
object InoxWrappers {
  def ast(context: Z3Context, ptr: Long): Z3AST = new Z3AST(ptr, context)

  def sort(context: Z3Context, ptr: Long): Z3Sort = new Z3Sort(ptr, context)
}
