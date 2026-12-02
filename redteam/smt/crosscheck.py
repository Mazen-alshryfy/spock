#!/usr/bin/env python3
"""Re-run every query that spock sent to z3, each in a fresh z3, and look for wrong `unsat`s.

Input: z3tap session logs (`*.smt2`), which spock splits into queries with `(reset)`.
For each query with `(check-sat)` it prints the fresh answer. When the query declares
abstract sorts (`(declare-sort T 0)`, spock's `type T;`), it also asks z3 with each such
sort replaced by a k-element enumeration, k = 1..MAXK. A finite model is a model of the
abstract query too, so `unsat` there with `sat` at some k is a solver bug, not a proof.
With --euf it also asks z3's new core (sat.euf=true): one core saying sat and the other
unsat is a DISAGREE, and one of them is wrong (this caught a wrong `sat` in 5.4.1).

usage: crosscheck.py [--maxk 3] [--timeout 20] [--euf] [--all] LOG.smt2...
exit 1 if any query is a LIE or a DISAGREE."""
import argparse, re, subprocess, sys

SORT = re.compile(r"\(declare-sort ([^\s()]+) 0\)")

def answer(text, timeout, *opts):
    p = subprocess.run(["z3", "-in", "-smt2", f"-T:{timeout}", *opts], input=text,
                       capture_output=True, text=True)
    words = [w for w in p.stdout.split() if w in ("sat", "unsat", "unknown")]
    if "(error" in p.stdout:
        return "error"
    return words[-1] if words else "none"

def finite(text, sorts, k):
    for s in sorts:
        ctors = " ".join(f"(__k_{s}_{i})" for i in range(k))
        text = text.replace(f"(declare-sort {s} 0)", f"(declare-datatypes (({s} 0)) (({ctors})))")
    return text

def queries(path):
    chunk = []
    for line in open(path, encoding="utf-8", errors="replace"):
        if line.strip() == "(reset)":
            if chunk:
                yield "".join(chunk)
            chunk = []
        elif not line.lstrip().startswith(("(get-value", "(get-info", "(get-model")):
            chunk.append(line)
    if chunk:
        yield "".join(chunk)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("logs", nargs="+")
    ap.add_argument("--maxk", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--all", action="store_true", help="print every query, not only lies")
    ap.add_argument("--euf", action="store_true", help="also compare with sat.euf=true")
    a = ap.parse_args()
    lies = 0
    for path in a.logs:
        for i, q in enumerate(queries(path)):
            if "(check-sat)" not in q:
                continue
            fresh = answer(q, a.timeout)
            sorts = SORT.findall(q)
            note = ""
            if fresh == "unsat" and sorts:
                for k in range(1, a.maxk + 1):
                    if answer(finite(q, sorts, k), a.timeout) == "sat":
                        note = f"LIE: unsat, but sat with |{','.join(sorts)}| = {k}"
                        lies += 1
                        break
            if not note and a.euf and fresh in ("sat", "unsat"):
                other = answer(q, a.timeout, "sat.euf=true")
                if other in ("sat", "unsat") and other != fresh:
                    note = f"DISAGREE: default core {fresh}, sat.euf=true {other}"
                    lies += 1
            goal = [l for l in q.splitlines() if l.startswith("(assert")]
            goal = goal[-1][:100] if goal else ""
            if note or a.all:
                print(f"{path} query {i}: fresh={fresh} {note}\n    last assert: {goal}")
    print(f"{lies} lie(s)")
    sys.exit(1 if lies else 0)

if __name__ == "__main__":
    main()
