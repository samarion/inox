#!/usr/bin/env python3
"""Prints, for each rule of RULES, the answer files whose certificates record steps of it, and
examples: the simplification entry (head of the list that holds the `steps`) with the steps."""
import sys, os, re
RULES = ["drop-variables", "prenex", "merge", "matchers", "lift-assumptions", "lift", "fold", "unused"]
FULL = sys.argv[2] if len(sys.argv) > 2 else ""

def tokens(s):
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if c in " \t\r\n": i += 1
        elif c == ";":
            while i < n and s[i] != "\n": i += 1
        elif c in "()": yield c; i += 1
        elif c == '"':
            j = i + 1
            while j < n:
                if s[j] == '"':
                    if j + 1 < n and s[j+1] == '"': j += 2; continue
                    break
                j += 1
            yield s[i:j+1]; i = j + 1
        elif c == "|":
            j = s.index("|", i + 1); yield s[i:j+1]; i = j + 1
        else:
            j = i
            while j < n and s[j] not in ' \t\r\n()";': j += 1
            yield s[i:j]; i = j

def parse(s):
    stack = [[]]
    for t in tokens(s):
        if t == "(": stack.append([])
        elif t == ")":
            if len(stack) > 1:
                x = stack.pop(); stack[-1].append(x)
        else: stack[-1].append(t)
    return stack[0]

def show(x):
    return x if isinstance(x, str) else "(" + " ".join(show(y) for y in x) + ")"

def walk(x, parent, out):
    if isinstance(x, list):
        if x and x[0] == "steps": out.append((parent, x))
        for y in x: walk(y, x, out)

hits = {r: [] for r in RULES}
for f in sorted(os.listdir(sys.argv[1])):
    if not f.endswith(".txt"): continue
    text = open(os.path.join(sys.argv[1], f), errors="replace").read()
    if "(steps" not in text: continue
    out = []
    try: walk(parse(text), None, out)
    except Exception as e: print("parse error", f, e); continue
    for parent, steps in out:
        rules = [s[0] for s in steps[1:] if isinstance(s, list) and s and isinstance(s[0], str)]
        if FULL and FULL in f:
            print("=== FULL", f); print(show(parent)[:6000]); print()
        for r in RULES:
            if r in rules: hits[r].append((f, parent, steps))

for r in RULES:
    files = sorted({f for f, _, _ in hits[r]})
    print(f"##### {r}: {len(files)} files, {len(hits[r])} simplifications")
    for f in files[:25]: print("  ", f)
    seen = set(); shown = 0
    for f, parent, steps in sorted(hits[r], key=lambda h: len(show(h[1]))):
        if f in seen or shown >= 5: continue
        seen.add(f); shown += 1
        print(f"--- example from {f}")
        print(show(parent)[:3000])
    print()
