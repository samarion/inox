#!/usr/bin/env python3
"""Summarizes the SMT-LIB sessions recorded with -Dinox.smt-stats-dir, and compares two runs.

  smt_session_stats.py summary <dir>
  smt_session_stats.py compare <base dir> <head dir>

The comparison counts the answers of the head run that a cache filled by the base run would have
given back: those whose session prefix (every command up to the one answered) has the same hash.
"""
import collections
import os
import sys


def load(d):
    """The answered commands of each session file, and the totals of their sessions."""
    points = []  # (hash, head, sent, answer bytes, micros, short answer)
    sessions = commands = sent = 0
    for root, _, files in os.walk(d):
        for f in files:
            if not f.endswith(".tsv"):
                continue
            sessions += 1
            for line in open(os.path.join(root, f)):
                p = line.rstrip("\n").split("\t")
                if p[0] == "#end":
                    commands += int(p[1])
                    sent += int(p[2])
                elif len(p) == 6:
                    points.append((p[0], p[1], int(p[2]), int(p[3]), int(p[4]), p[5]))
    return points, sessions, commands, sent


def mb(n):
    return f"{n / 1e6:.1f} MB"


def summary(d):
    points, sessions, commands, sent = load(d)
    by_head = collections.defaultdict(lambda: [0, 0, 0])
    answers = collections.Counter()
    for _, head, _, size, micros, short in points:
        e = by_head[head]
        e[0] += 1
        e[1] += size
        e[2] += micros
        if head.startswith("check-sat"):
            answers[short] += 1
    keys = len({p[0] for p in points})
    answer_bytes = sum(p[3] for p in points)
    total_s = sum(p[4] for p in points) / 1e6
    print(f"{sessions} solver sessions, {commands} commands, {mb(sent)} sent to the solvers")
    print(f"{len(points)} answered commands ({keys} distinct session prefixes), {mb(answer_bytes)} of answers, "
          f"{total_s:.0f} s waiting for answers")
    print(f"Cache estimate: {mb(keys * 16 + answer_bytes)} uncompressed (16-byte keys and the answers)")
    print()
    print("| command | count | answer bytes | time |\n|---|---:|---:|---:|")
    for head, (n, size, micros) in sorted(by_head.items(), key=lambda kv: -kv[1][2]):
        print(f"| {head} | {n} | {mb(size)} | {micros / 1e6:.0f} s |")
    print()
    print("check-sat answers: " + ", ".join(f"{a} {n}" for a, n in answers.most_common()))


def compare(base, head):
    base_points, *_ = load(base)
    head_points, *_ = load(head)
    known = {p[0] for p in base_points}
    hits = [p for p in head_points if p[0] in known]
    total_t = sum(p[4] for p in head_points)
    hit_t = sum(p[4] for p in hits)
    checks = [p for p in head_points if p[1].startswith("check-sat")]
    check_hits = [p for p in checks if p[0] in known]
    print(f"Answers of the head run found in the base run: {len(hits)} of {len(head_points)} "
          f"({100 * len(hits) / max(1, len(head_points)):.1f}%)")
    print(f"check-sat: {len(check_hits)} of {len(checks)} ({100 * len(check_hits) / max(1, len(checks)):.1f}%)")
    print(f"Solver time a cache would have saved: {hit_t / 1e6:.0f} s of {total_t / 1e6:.0f} s "
          f"({100 * hit_t / max(1, total_t):.1f}%)")


if __name__ == "__main__":
    if sys.argv[1] == "summary":
        summary(sys.argv[2])
    elif sys.argv[1] == "compare":
        compare(sys.argv[2], sys.argv[3])
    else:
        sys.exit(__doc__)
