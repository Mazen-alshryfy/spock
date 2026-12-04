#!/usr/bin/env python3
"""setchain_gen.py LO HI DIR: specs with left-associated chains of `|`, `&`, `-` (sets and
ints) and `++` (sequences), the chains 258dd3f lowers in a loop, in contexts with an expected
type (a field, a fn's result) and without (`let`, `in`, `.len()`, `==`), led by `{}`, `[]`,
`None` and literals, over sets of ints, of options, of tuples and of sets. For irdiff.py:
the IR and every diagnostic must be the old recursive path's."""
import os, random, sys

lo, hi, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
os.makedirs(out, exist_ok=True)

HEAD = """struct State {
    s: Set<0..=5>,
    t: Set<0..=5>,
    q: Seq<0..=3>,
    x: 0..=7,
    os: Set<Option<0..=3>>,
    ps: Set<(0..=2, Bool)>,
    ss: Set<Set<0..=2>>,
}
"""

def set_term(r, kind):
    if kind == "int":
        return r.choice(["self.s", "self.t", "{}", "{1}", "{1, 2}", "{0, 5}", "{self.x % 6}",
                         "{ v for v in 0..=5 if v % 2 == 0 }",
                         "(if self.x > 3 { {1} } else { {} })", "(if self.x > 3 { self.s } else { self.t })",
                         "({ let k = self.x % 6; {k} })"])
    if kind == "opt":
        return r.choice(["self.os", "{}", "{None}", "{Some(1)}", "{Some(self.x % 4)}", "{None, Some(3)}",
                         "(if self.x > 2 { {None} } else { {} })"])
    if kind == "tup":
        return r.choice(["self.ps", "{}", "{(1, true)}", "{(2, false), (0, true)}", "{(self.x % 3, self.x > 3)}"])
    return r.choice(["self.ss", "{}", "{{}}", "{{1}}", "{{0, 2}, {}}", "{self.s & {0, 1, 2}}" if False else "{{self.x % 3}}"])

def seq_term(r):
    return r.choice(["self.q", "[]", "[1]", "[1, 2]", "[self.x % 4]", "(if self.x > 3 { [3] } else { [] })"])

def int_term(r):
    return r.choice(["self.x", "1", "2", "(self.x % 3)", "7", "(self.x * 2)", "self.s.len()"])

def chain(r, kind, n):
    if kind == "seq":
        terms = [seq_term(r) for _ in range(n)]
        ops = ["++"] * (n - 1)
    elif kind == "intminus":
        terms = [int_term(r) for _ in range(n)]
        ops = ["-"] * (n - 1)
    else:
        terms = [set_term(r, kind) for _ in range(n)]
        op = r.choice(["|", "&", "-"])
        ops = [op if r.random() < 0.85 else r.choice(["|", "&", "-"]) for _ in range(n - 1)]
    # Now and then a parenthesized chain on the right, which is its own chain.
    out = terms[0]
    for op, t in zip(ops, terms[1:]):
        if r.random() < 0.08 and kind not in ("intminus",):
            inner = chain(r, kind, r.randint(2, 4))
            t = f"({inner})"
        out = f"{out} {op} {t}"
    return out

def gen(seed):
    r = random.Random(seed)
    n = lambda: r.choice([2, 3, 4, 5, 8, 13, 30, 60])
    fns, invs = [], []
    # Contexts with an expected type.
    s_upd = chain(r, "int", n())
    os_upd = chain(r, "opt", n())
    ps_upd = chain(r, "tup", n())
    ss_upd = chain(r, "set", n())
    fns.append(f"    fn fs(self) -> Set<0..=5> {{ {chain(r, 'int', n())} }}")
    fns.append(f"    fn fq(self) -> Seq<0..=3> {{ {chain(r, 'seq', n())} }}")
    # Contexts without one.
    k = r.choice(["int", "opt", "tup", "set"])
    invs.append(f"    fn i0(self) -> Bool {{ let c = {chain(r, k, n())}; c.len() <= 64 }}")
    invs.append(f"    fn i1(self) -> Bool {{ ({chain(r, 'seq', n())}).len() < 1000 }}")
    invs.append(f"    fn i2(self) -> Bool {{ !(9 in {chain(r, 'int', n())}) }}")
    invs.append(f"    fn i3(self) -> Bool {{ {chain(r, 'intminus', n())} < 100 }}")
    invs.append(f"    fn i4(self) -> Bool {{ ({chain(r, 'int', n())}) == ({chain(r, 'int', n())}) || true }}")
    invs.append(f"    fn i5(self) -> Bool {{ self.fs().len() <= 6 && self.fq().len() < 1000 }}")
    src = HEAD + "impl State {\n"
    src += "    action init() -> State { State { s: {}, t: {1}, q: [], x: 0, os: {}, ps: {}, ss: {} } }\n"
    src += (f"    action step(self) -> State {{ require self.x < 7; Self {{ ..self, x: self.x + 1, s: {s_upd}, "
            f"os: {os_upd}, ps: {ps_upd}, ss: {ss_upd} }} }}\n")
    src += "\n".join(fns + invs) + "\n}\n"
    names = ", ".join(f"State::i{i}" for i in range(len(invs)))
    src += f"model m {{ init = State::init; next = State::step; deadlock = false; invariants = [{names}]; }}\n"
    return src

for seed in range(lo, hi):
    open(os.path.join(out, f"sc_{seed}.spock"), "w").write(gen(seed))
print(f"wrote {hi - lo} specs to {out}")
