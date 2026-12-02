#!/usr/bin/env python3
"""Shrink an SMT-LIB query term by term while it keeps a wrong `unsat` (unsat with its
abstract sorts, sat once each is a K-element enumeration). Tries dropping top-level
commands, then replacing each subterm with one of its children, `true` or `false`, to a
fixpoint. Ill-sorted candidates are rejected by z3 itself. Run minimize.py first. With
--oracle euf it keeps a disagreement between z3's default core and sat.euf=true instead.

usage: reduce.py QUERY.smt2 [--k 1] [--timeout 20] > SMALL.smt2"""
import argparse, sys
from crosscheck import SORT, answer, finite

def parse(text):
    toks, i = [], 0
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
        elif c in "()":
            toks.append(c); i += 1
        elif c == ";":
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            j = i
            if c == "|":
                j = text.index("|", i + 1) + 1
            else:
                while j < len(text) and not text[j].isspace() and text[j] not in "()":
                    j += 1
            toks.append(text[i:j]); i = j
    pos = 0
    def node():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t != "(":
            return t
        out = []
        while toks[pos] != ")":
            out.append(node())
        pos += 1
        return out
    cmds = []
    while pos < len(toks):
        cmds.append(node())
    return cmds

def show(n):
    return n if isinstance(n, str) else "(" + " ".join(show(x) for x in n) + ")"

def paths(n, here=()):
    yield here
    if isinstance(n, list):
        for i, c in enumerate(n):
            yield from paths(c, here + (i,))

def get(n, p):
    for i in p:
        n = n[i]
    return n

def put(n, p, v):
    if not p:
        return v
    n = list(n)
    n[p[0]] = put(n[p[0]], p[1:], v)
    return n

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("query")
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--oracle", choices=["abstract", "euf"], default="abstract",
                    help="abstract: unsat, but sat with finite sorts; euf: the default core "
                         "and sat.euf=true disagree in the same way as on the input")
    a = ap.parse_args()
    cmds = parse(open(a.query).read())

    want = None

    def bad(cs):
        text = "\n".join(show(c) for c in cs) + "\n"
        if "(check-sat)" not in text:
            return False
        if a.oracle == "euf":
            got = (answer(text, a.timeout), answer(text, a.timeout, "sat.euf=true"))
            return got == want if want else got in (("sat", "unsat"), ("unsat", "sat"))
        sorts = SORT.findall(text)
        return (sorts and answer(text, a.timeout) == "unsat"
                and answer(finite(text, sorts, a.k), a.timeout) == "sat")

    if a.oracle == "euf":
        want = (answer("\n".join(show(c) for c in cmds) + "\n", a.timeout),
                answer("\n".join(show(c) for c in cmds) + "\n", a.timeout, "sat.euf=true"))

    if not bad(cmds):
        sys.exit("the query doesn't show the bug")
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(cmds):
            if bad(cmds[:i] + cmds[i + 1:]):
                cmds = cmds[:i] + cmds[i + 1:]; changed = True
            else:
                i += 1
        for ci in range(len(cmds)):
            if not isinstance(cmds[ci], list) or cmds[ci][0] in ("declare-sort", "check-sat"):
                continue
            progress = True
            while progress:
                progress = False
                for p in list(paths(cmds[ci]))[1:]:
                    try:
                        sub = get(cmds[ci], p)
                    except (IndexError, TypeError):
                        continue
                    if not isinstance(sub, list):
                        continue  # leave atoms alone: they may be binder names
                    cands = sub + ["true", "false"]
                    for c in cands:
                        if c == sub or (isinstance(c, list) and not c):
                            continue
                        new = put(cmds[ci], p, c)
                        trial = cmds[:ci] + [new] + cmds[ci + 1:]
                        if len(show(new)) < len(show(cmds[ci])) and bad(trial):
                            cmds = trial; progress = changed = True
                            break
                    if progress:
                        break
    print("\n".join(show(c) for c in cmds))

if __name__ == "__main__":
    main()
