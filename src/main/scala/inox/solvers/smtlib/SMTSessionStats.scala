/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import java.io.{BufferedWriter, File, FileWriter}
import java.security.MessageDigest
import java.util.concurrent.atomic.AtomicLong

import _root_.smtlib.trees.Terms.SExpr
import _root_.smtlib.printer.RecursivePrinter

/** Measurement only: with `-Dinox.smt-stats-dir=<dir>`, each SMT-LIB solver session writes one file to
  * `<dir>`, with a line per command that gets an answer other than `success` (check-sat, get-model,
  * ...): the hash of the session up to and including the command, the command's head symbol, the
  * bytes sent in the session so far, the size in bytes of the answer, the time to get the answer in
  * microseconds and, for a short answer, the answer itself. A last line gives the number of commands
  * of the session and their size. Two runs can then be compared by their prefix hashes, to see which
  * answers a cache keyed on them would have given back. */
object SMTSessionStats {
  private val dir: Option[File] = sys.props.get("inox.smt-stats-dir").map { d =>
    val f = new File(d); f.mkdirs(); f
  }
  private val counter = new AtomicLong(0)

  def enabled: Boolean = dir.isDefined

  // the sessions that are not closed yet, written at exit
  private val open = java.util.concurrent.ConcurrentHashMap.newKeySet[Session]()
  if (enabled) Runtime.getRuntime.addShutdownHook(new Thread(() => open.forEach(_.close())))

  final class Session(target: String) {
    private val digest = MessageDigest.getInstance("SHA-256")
    private val lines = new StringBuilder
    private var closed = false
    private var commands = 0L
    private var commandBytes = 0L
    open.add(this)

    def apply(cmd: SExpr)(run: => SExpr): SExpr = {
      val command = RecursivePrinter.toString(cmd)
      val bytes = command.getBytes("UTF-8")
      digest.update(bytes)
      digest.update(0.toByte)
      val hash = digest.clone().asInstanceOf[MessageDigest].digest().take(16).map("%02x".format(_)).mkString
      // the commands are mostly smtlib's command classes, not lists, so the head is read from the text
      val head = command.dropWhile(c => c == '(' || c.isWhitespace).takeWhile(c => !c.isWhitespace && c != '(' && c != ')') match {
        case "" => "?"
        case h => h
      }
      val start = System.nanoTime()
      val res = try Right(run) catch { case e: Exception => Left(e) }
      val micros = (System.nanoTime() - start) / 1000
      val answer = res.fold(e => String.valueOf(e.getMessage), r => RecursivePrinter.toString(r)).trim
      // the answer itself for short ones (sat, unsat, unknown, success), its size otherwise
      val shortAnswer = if (answer.length <= 16 && !answer.exists(_.isWhitespace)) answer else "-"
      lines.synchronized {
        commands += 1
        commandBytes += bytes.length
        // the commands answered with `success` (declarations, assertions, push, pop) only count
        if (answer != "success") {
          lines ++= s"$hash\t$head\t$commandBytes\t${answer.getBytes("UTF-8").length}\t$micros\t$shortAnswer\n"
        }
      }
      res.fold(throw _, identity)
    }

    def close(): Unit = lines.synchronized {
      if (!closed) {
        closed = true
        open.remove(this)
        dir.foreach { d =>
          val f = new File(d, s"${ProcessHandle.current().pid()}-${counter.incrementAndGet()}-$target.tsv")
          val w = new BufferedWriter(new FileWriter(f))
          try { w.write(lines.toString); w.write(s"#end\t$commands\t$commandBytes\n") } finally w.close()
        }
      }
    }
  }
}
