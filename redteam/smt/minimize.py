#!/usr/bin/env python3
"""Delta-debug an SMT-LIB query, keeping a wrong `unsat`: it stays `unsat` with its abstract
sorts (`declare-sort`) and `sat` once each of them is a K-element enumeration. Works on
top-level commands (balanced s-expressions), so the result always parses.

usage: minimize.py QUERY.smt2 [--k 1] [--timeout 20] > MIN.smt2"""
import argparse, sys
from crosscheck import SORT, answer, finite

def commands(text):
    out, depth, cur, in_str = [], 0, [], False
    for ch in text:
        if depth == 0 and not cur and ch.isspace():
            continue
        cur.append(ch)
        if ch == '"':
            in_str = not in_str
        elif not in_str and ch == "(":
            depth += 1
        elif not in_str and ch == ")":
            depth -= 1
            if depth == 0:
                out.append("".join(cur)); cur = []
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("query")
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--oracle", choices=["abstract", "euf"], default="abstract",
                    help="abstract: unsat, but sat with finite sorts; euf: the default core "
                         "and sat.euf=true disagree in the same way as on the input")
    a = ap.parse_args()
    cmds = [c for c in commands(open(a.query).read())
            if not c.startswith(("(get-value", "(get-info", "(get-model"))]

    want = None

    def bad(cs):
        text = "\n".join(cs) + "\n"
        if "(check-sat)" not in text:
            return False
        if a.oracle == "euf":
            got = (answer(text, a.timeout), answer(text, a.timeout, "sat.euf=true"))
            return got == want if want else got in (("sat", "unsat"), ("unsat", "sat"))
        sorts = SORT.findall(text)
        return (sorts and answer(text, a.timeout) == "unsat"
                and answer(finite(text, sorts, a.k), a.timeout) == "sat")

    if a.oracle == "euf":
        want = (answer("\n".join(cmds) + "\n", a.timeout),
                answer("\n".join(cmds) + "\n", a.timeout, "sat.euf=true"))

    if not bad(cmds):
        sys.exit("the query doesn't show the bug (unsat abstract, sat finite)")
    n = 2
    while len(cmds) >= 2:
        size = max(1, len(cmds) // n)
        for i in range(0, len(cmds), size):
            cand = cmds[:i] + cmds[i + size:]
            if bad(cand):
                cmds, n = cand, max(n - 1, 2)
                break
        else:
            if size == 1:
                break
            n = min(len(cmds), n * 2)
    print("\n".join(cmds))

if __name__ == "__main__":
    main()
