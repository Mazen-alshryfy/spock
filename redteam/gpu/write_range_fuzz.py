#!/usr/bin/env python3
"""Write-range fuzzer for spock_gpu (2871dff, P2-AV): since 2871dff, a write whose value
`value_range` (lower.rs) proves fits its field is emitted with no range check and no early
return. If that interval is ever narrower than the values the expression can take, the GPU writes
wrapped bits where the engine reports a range error (or, for an `Int` field, keeps a value past
the packed width that the engine checks fine): a wrong state, so possibly a wrong answer.

Each seed is a small model: two or three inputs (Range fields, sometimes a set, a sequence, a
struct or an unbounded Int), actions that set each input to any value of its type, and one write
of a random expression over the inputs (+ - * / %, negation, if/else on comparisons, let, set
len/min/max, sequence len and head, struct fields, map lookups) into a target field. The target's
range is the expression's exact range over every input value (computed here by brute force) with
one end, both or neither moved in by one, so the write's check is needed for exactly the values
the engine rejects: it reports the field's type invariant (`State.t: lo..=hi`) at the first state
that holds such a value, and the GPU must report it too, at the same depth. Targets: a Range
field, a map value (an indexed write), a sequence element, or an `Int` field scaled past a packed
width (6, 8 or 16 bits), with an invariant that holds exactly when the value was written right.

gpucheck's RAW rows are compared (the engine against packed and Metal/CUDA): the verdict kind,
and distinct, generated and depth when both say ok. The packed evaluator keeps every check, so a
row where it agrees with the engine and Metal/CUDA doesn't is the elision.
Generator 2 (the default since 16o; `--gen 1` for the seeds of 16n and before) adds Enum,
UnsignedInt (programs with no subtraction), struct, tuple, Option and variant targets; writes
through a `let`, an if/else of two writes and a `one_of` variable; reads through maps of structs
and enums, struct literals whose computed field leaves its range, sets of more than 64 elements,
Option and variant payloads; and big inputs that take programs out of i32 mode. Each spec's MSL is
dumped to tally whether the write's check was kept or elided, and that is a second oracle: a
narrowed target (some value it gets is outside the field) whose write has no check means
`value_range` claimed too narrow an interval, whatever the GPU then answers.
  write_range_fuzz.py [--gpucheck BIN] [--seeds A:B] [--out DIR] [--backends packed,metal] [--gen 2]
Run it inside the GPU slot (fuzz_chunks.py, or /tmp/axo-gpu/gpu-run ... with-timeout).
Exits 1 when a seed deviates; keeps only the specs that do."""
import argparse, json, os, random, subprocess, sys
from itertools import product

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import common  # noqa: E402

ERR = object()  # an evaluation error (division by zero, empty min, index past the length)


def tdiv(a, b):
    if b == 0:
        return ERR
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def trem(a, b):
    if b == 0:
        return ERR
    return a - b * tdiv(a, b)


class Gen:
    def __init__(self, rng):
        self.r = rng
        self.inputs = []  # (name, kind, info): ("range", lo, hi) | ("set", lo, hi) | ("seq", lo, hi, cap) | ("pt", (xlo,xhi), (ylo,yhi)) | ("map", lo, hi)

    def rng_range(self):
        lo = self.r.randint(-4, 2)
        return lo, lo + self.r.randint(1, 4)

    def make_inputs(self):
        names = iter("abcd")
        n_scalar = self.r.randint(1, 3)
        for _ in range(n_scalar):
            lo, hi = self.rng_range()
            self.inputs.append((next(names), ("range", lo, hi)))
        extra = self.r.random()
        if extra < 0.18:
            lo = self.r.choice([-2, 0, 1])
            self.inputs.append(("s", ("set", lo, lo + self.r.randint(2, 3))))
        elif extra < 0.36:
            lo, hi = self.rng_range()
            self.inputs.append(("q", ("seq", lo, hi, self.r.choice([1, 2]))))
        elif extra < 0.52:
            self.inputs.append(("p", ("pt", self.rng_range(), self.rng_range())))
        elif extra < 0.66:
            lo, hi = self.rng_range()
            self.inputs.append(("mm", ("map", lo, hi)))
        elif extra < 0.76:
            self.inputs.append(("n", ("int", -self.r.choice([2, 3]), self.r.choice([2, 3]))))

    # Expressions are (src, fn) pairs: the spock source and a Python evaluator over an env dict.
    def leaf(self):
        r = self.r
        choices = []
        for (n, k) in self.inputs:
            if k[0] in ("range", "int"):
                choices.append((f"self.{n}", (lambda n: lambda e: e[n])(n)))
            elif k[0] == "set":
                choices.append((f"self.{n}.len()", (lambda n: lambda e: len(e[n]))(n)))
                c = r.randint(-1, 1)
                for m, f in (("min", min), ("max", max)):
                    choices.append((f"(if self.{n}.len() > 0 {{ self.{n}.{m}() }} else {{ {c} }})",
                                    (lambda n, f, c: lambda e: f(e[n]) if e[n] else c)(n, f, c)))
            elif k[0] == "seq":
                c = r.randint(-1, 1)
                choices.append((f"self.{n}.len()", (lambda n: lambda e: len(e[n]))(n)))
                choices.append((f"(if self.{n}.len() > 0 {{ self.{n}[0] }} else {{ {c} }})",
                                (lambda n, c: lambda e: e[n][0] if e[n] else c)(n, c)))
                choices.append((f"(if self.{n}.len() > 0 {{ self.{n}[self.{n}.len() - 1] }} else {{ {c} }})",
                                (lambda n, c: lambda e: e[n][-1] if e[n] else c)(n, c)))
            elif k[0] == "pt":
                choices.append((f"self.{n}.x", (lambda n: lambda e: e[n][0])(n)))
                choices.append((f"self.{n}.y", (lambda n: lambda e: e[n][1])(n)))
                lo, hi = k[1]
                c = r.randint(lo, hi)
                # A struct value chosen at run time, then a field of it (ExtractBits).
                choices.append((f"(if self.{n}.y > {k[2][0]} {{ self.{n} }} else {{ Pt {{ x: {c}, y: {k[2][0]} }} }}).x",
                                (lambda n, c, ylo: lambda e: e[n][0] if e[n][1] > ylo else c)(n, c, k[2][0])))
            elif k[0] == "map":
                c = r.randint(-1, 1)
                key = r.randint(0, 1)
                choices.append((f"self.{n}.len()", (lambda n: lambda e: len(e[n]))(n)))
                choices.append((f"(if self.{n}.contains_key({key}) {{ self.{n}[{key}] }} else {{ {c} }})",
                                (lambda n, key, c: lambda e: e[n].get(key, c))(n, key, c)))
        k = r.randint(-3, 3)
        choices.append((str(k) if k >= 0 else f"(0 - {-k})", lambda e, k=k: k))
        return r.choice(choices)

    def cond(self, d):
        r = self.r
        a, b = self.expr(d + 1), self.expr(d + 1)
        op = r.choice(["<", "<=", "==", "!=", ">", ">="])
        f = {"<": lambda x, y: x < y, "<=": lambda x, y: x <= y, "==": lambda x, y: x == y,
             "!=": lambda x, y: x != y, ">": lambda x, y: x > y, ">=": lambda x, y: x >= y}[op]

        def ev(e, a=a, b=b, f=f):
            x = a[1](e)
            if x is ERR:
                return ERR
            y = b[1](e)
            if y is ERR:
                return ERR
            return f(x, y)
        return (f"{a[0]} {op} {b[0]}", ev)

    def expr(self, d=0):
        r = self.r
        if d >= 3 or r.random() < 0.25:
            return self.leaf()
        c = r.random()
        if c < 0.50:
            op = r.choice(["+", "-", "*", "+", "-", "/", "%"])
            a, b = self.expr(d + 1), self.expr(d + 1)
            if op in "/%" and r.random() < 0.9:
                # Mostly a divisor that can't be zero, so the run gets past the division.
                k = r.choice([1, 2, 3])
                b0 = b
                b = (f"(if {b0[0]} == 0 {{ {k} }} else {{ {b0[0]} }})",
                     lambda e, b0=b0, k=k: ERR if b0[1](e) is ERR else (k if b0[1](e) == 0 else b0[1](e)))
            f = {"+": lambda x, y: x + y, "-": lambda x, y: x - y, "*": lambda x, y: x * y,
                 "/": tdiv, "%": trem}[op]

            def ev(e, a=a, b=b, f=f):
                x = a[1](e)
                if x is ERR:
                    return ERR
                y = b[1](e)
                if y is ERR:
                    return ERR
                return f(x, y)
            return (f"({a[0]} {op} {b[0]})", ev)
        if c < 0.60:
            a = self.expr(d + 1)
            return (f"(0 - {a[0]})", lambda e, a=a: ERR if a[1](e) is ERR else -a[1](e))
        if c < 0.82:
            cc, t, o = self.cond(d + 1), self.expr(d + 1), self.expr(d + 1)

            def ev(e, cc=cc, t=t, o=o):
                cv = cc[1](e)
                if cv is ERR:
                    return ERR
                return t[1](e) if cv else o[1](e)
            return (f"(if {cc[0]} {{ {t[0]} }} else {{ {o[0]} }})", ev)
        # A let, in an if so the block is an expression: the value is evaluated even if unused.
        v = f"v{d}{r.randint(0, 99)}"
        val, body = self.expr(d + 1), self.expr(d + 1)
        use = r.choice(["+", "-", "*"])
        fu = {"+": lambda x, y: x + y, "-": lambda x, y: x - y, "*": lambda x, y: x * y}[use]

        def ev(e, val=val, body=body, fu=fu):
            x = val[1](e)
            if x is ERR:
                return ERR
            y = body[1](e)
            if y is ERR:
                return ERR
            return fu(x, y)
        return (f"(if true {{ let {v} = {val[0]}; {v} {use} {body[0]} }} else {{ 0 }})", ev)

    def domain(self, k):
        if k[0] in ("range", "int"):
            return list(range(k[1], k[2] + 1))
        if k[0] == "set":
            elems = list(range(k[1], k[2] + 1))
            out = []
            for mask in range(1 << len(elems)):
                out.append(sorted(x for i, x in enumerate(elems) if mask >> i & 1))
            return out
        if k[0] == "seq":
            vals = list(range(k[1], k[2] + 1))
            out = [[]]
            for n in range(1, k[3] + 1):
                out += [list(t) for t in product(vals, repeat=n)]
            return out
        if k[0] == "pt":
            return [(x, y) for x in range(k[1][0], k[1][1] + 1) for y in range(k[2][0], k[2][1] + 1)]
        if k[0] == "map":
            vals = [None] + list(range(k[1], k[2] + 1))
            out = []
            for v0 in vals:
                for v1 in vals:
                    m = {}
                    if v0 is not None: m[0] = v0
                    if v1 is not None: m[1] = v1
                    out.append(m)
            return out
        raise ValueError(k)


def ty(k):
    if k[0] == "range": return f"{k[1]}..={k[2]}"
    if k[0] == "int": return "Int"
    if k[0] == "set": return f"Set<{k[1]}..={k[2]}>"
    if k[0] == "seq": return f"Seq<{k[1]}..={k[2]}>"
    if k[0] == "pt": return "Pt"
    if k[0] == "map": return f"Map<0..=1, {k[1]}..={k[2]}>"


def init_val(k):
    if k[0] in ("range", "int"): return str(max(k[1], min(0, k[2])))
    if k[0] == "set": return "{}"
    if k[0] == "seq": return "[]"
    if k[0] == "pt": return f"Pt {{ x: {k[1][0]}, y: {k[2][0]} }}"
    if k[0] == "map": return "{}"


def setters(n, k):
    """Actions that take input `n` to every value of its type (with the others)."""
    if k[0] in ("range", "int"):
        return [f"    action set_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: v }} }}"]
    if k[0] == "set":
        return [f"    action add_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n} | {{v}} }} }}",
                f"    action del_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n} - {{v}} }} }}"]
    if k[0] == "seq":
        return [f"    action push_{n}(self) -> State {{ require self.{n}.len() < {k[3]}; let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n}.push(v) }} }}",
                f"    action pop_{n}(self) -> State {{ require self.{n}.len() > 0; Self {{ ..self, {n}: self.{n}.tail() }} }}"]
    if k[0] == "pt":
        return [f"    action setx_{n}(self) -> State {{ let v = one_of({k[1][0]}..={k[1][1]}); Self {{ ..self, {n}: Pt {{ ..self.{n}, x: v }} }} }}",
                f"    action sety_{n}(self) -> State {{ let v = one_of({k[2][0]}..={k[2][1]}); Self {{ ..self, {n}: Pt {{ ..self.{n}, y: v }} }} }}"]
    if k[0] == "map":
        return [f"    action put_{n}(self) -> State {{ let key = one_of(0..=1); let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n}.update(key, v) }} }}",
                f"    action rm_{n}(self) -> State {{ let key = one_of(0..=1); Self {{ ..self, {n}: self.{n}.remove(key) }} }}"]


def model(seed):
    r = random.Random(seed * 7919 + 11)
    g = Gen(r)
    g.make_inputs()
    src, ev = g.expr()
    doms = [(n, g.domain(k)) for (n, k) in g.inputs]
    vals, errs = set(), 0
    for combo in product(*[d for (_, d) in doms]):
        env = {n: v for (n, _), v in zip(doms, combo)}
        v = ev(env)
        if v is ERR:
            errs += 1
        else:
            vals.add(v)
    if not vals:
        return None
    tlo, thi = min(vals), max(vals)
    target = r.choice(["range", "range", "map", "seq", "int"])
    d1, d2 = (0, 0)
    if thi - tlo >= 2:
        d1, d2 = r.choice([(0, 0), (1, 0), (0, 1), (1, 1)])
    lo, hi = tlo + d1, thi - d2
    scale = 1
    if target == "int":
        # Scale the value near a packed width: 6 bits hold -32..=31, 8 bits -128..=127.
        mag = max(abs(tlo), abs(thi), 1)
        scale = max(1, r.choice([32, 128, 32768]) // mag + r.choice([-1, 0, 1]))
    lines = ["struct Pt { x: %s, y: %s }" % (ty(("range",) + k[1]), ty(("range",) + k[2]))
             for (_, k) in g.inputs if k[0] == "pt"][:1]
    fields = [f"{n}: {ty(k)}" for (n, k) in g.inputs]
    tinit = max(lo, min(0, hi))
    if target == "range":
        fields.append(f"t: {lo}..={hi}")
        write = f"Self {{ ..self, t: self.val() }}"
        inv = "true"  # the engine's type invariant of t is the check
        tval = str(tinit)
    elif target == "map":
        fields.append(f"t: Map<0..=1, {lo}..={hi}>")
        write = f"Self {{ ..self, t: self.t.update(if self.val() > {tlo} {{ 1 }} else {{ 0 }}, self.val()) }}"
        inv = "true"
        tval = "{}"
    elif target == "seq":
        fields.append(f"t: Seq<{lo}..={hi}>")
        write = f"Self {{ ..self, t: if self.t.len() > 0 {{ self.t.tail().push(self.val()) }} else {{ self.t.push(self.val()) }} }}"
        inv = "true"
        tval = "[]"
    else:
        fields.append("t: Int")
        write = f"Self {{ ..self, t: self.val() * {scale} }}"
        inv = f"self.t >= {min(0, tlo * scale)} && self.t <= {max(0, thi * scale)}"
        tval = "0"
    lines.append("struct State { " + ", ".join(fields) + " }")
    lines.append("impl State {")
    inits = ", ".join(f"{n}: {init_val(k)}" for (n, k) in g.inputs)
    lines.append(f"    action init() -> State {{ State {{ {inits}, t: {tval} }} }}")
    calls = []
    for (n, k) in g.inputs:
        for a in setters(n, k):
            lines.append(a)
            calls.append("self." + a.split("action ")[1].split("(")[0] + "()")
    lines.append(f"    fn val(self) -> Int {{ {src} }}")
    lines.append(f"    action write(self) -> State {{ {write} }}")
    calls.append("self.write()")
    lines.append("    action next(self) -> State { any { " + ", ".join(calls) + " } }")
    lines.append(f"    fn inv(self) -> Bool {{ {inv} }}")
    cons = []
    for (n, k) in g.inputs:
        if k[0] == "int":
            lines.append(f"    fn bound_{n}(self) -> Bool {{ self.{n} >= {k[1]} && self.{n} <= {k[2]} }}")
            cons.append(f"State::bound_{n}")
    if target == "seq":
        lines.append("    fn tlen(self) -> Bool { self.t.len() <= 1 }")
        cons.append("State::tlen")
    lines.append("}")
    m = "model m { init = State::init; next = State::next; invariants = [State::inv];"
    if cons:
        m += f" constraints = [{', '.join(cons)}];"
    m += " deadlock = false; }"
    lines.append(m)
    meta = {"target": target, "true": [tlo, thi], "field": [lo, hi], "scale": scale, "errs": errs}
    return "\n".join(lines) + "\n", meta


# ---------------------------------------------------------------------------------------------
# Generator 2 (16o): more kinds of write, read through more kinds of packed value.
#   targets  Range, map value, Seq slot, Int (SignedInt, scaled near a width), Int in a program
#            with no subtraction (UnsignedInt: program_prefers_unsigned3), Enum, a struct
#            field, a tuple component, an Option payload, a variant payload
#   shapes   W0 `t: f(self)`; W1 `let v = f(self); t: v` (PreStep::Let); W3 `if c { t: f } else
#            { t: g }` (FieldWrite::If); W4 `let w = one_of(L..=H); t: f(self, w)` (OneOf)
#   reads    as generator 1, plus maps of structs and of enums (ReadIndexed, ExtractBits,
#            MapLen), struct literals whose computed field leaves its range (packed or kept
#            symbolic), sets of more than 64 elements (BitLen per chunk), Option and variant
#            payloads (match), enum comparisons, and big inputs (up to 2^30) that take the
#            program out of i32 mode
U3_OPS = ["+", "*", "+", "/", "%"]
ALL_OPS = ["+", "-", "*", "+", "-", "/", "%"]


class Gen2:
    def __init__(self, rng):
        self.r = rng
        self.inputs = []
        self.uint = rng.random() < 0.18   # no '-' anywhere: Int fields pack as UnsignedInt
        self.big = (not self.uint) and rng.random() < 0.22
        self.nE = rng.choice([2, 3, 4, 5, 7, 9])
        self.need_E = False
        self.pt = None   # ((xlo, xhi), (ylo, yhi)) when a Pt is declared
        self.w = None    # the name of a one_of variable a leaf may read

    def rr(self, width=4):
        lo = self.r.randint(0, 2) if self.uint else self.r.randint(-4, 2)
        return lo, lo + self.r.randint(1, width)

    def const(self):
        k = self.r.randint(0, 3) if self.uint else self.r.randint(-3, 3)
        if self.big and self.r.random() < 0.15:
            k = self.r.choice([40000, 65536, 70001, 1 << 20])
        return (str(k) if k >= 0 else f"(0 - {-k})", lambda e, k=k: k)

    def make_inputs(self):
        r = self.r
        names = iter("abc")
        for _ in range(r.randint(1, 3)):
            self.inputs.append((next(names), ("range",) + self.rr()))
        pool = ["set", "seq", "pt", "map", "enum", "pe", "me", "mp", "wset", "opt", "var"]
        if not self.uint:
            pool.append("int")
        if self.big:
            pool += ["big", "big"]
        for x in r.sample(pool, r.choice([1, 1, 2])):
            self.add_input(x)

    def ensure_pt(self):
        if self.pt is None:
            xlo = self.r.randint(0, 2) if self.uint else self.r.randint(-2, 1)
            self.pt = ((xlo, xlo + self.r.randint(1, 3)), (0, 1))

    def add_input(self, x):
        r = self.r
        if x == "set":
            lo = r.choice([0, 1]) if self.uint else r.choice([-2, 0, 1])
            self.inputs.append(("s", ("set", lo, lo + r.randint(2, 3))))
        elif x == "seq":
            self.inputs.append(("q", ("seq",) + self.rr() + (r.choice([1, 2]),)))
        elif x == "pt":
            self.ensure_pt()
            self.inputs.append(("p", ("pt",) + self.pt))
        elif x == "map":
            self.inputs.append(("mm", ("map",) + self.rr()))
        elif x == "int":
            self.inputs.append(("n", ("int", -r.choice([2, 3]), r.choice([2, 3]))))
        elif x == "enum":
            self.need_E = True
            self.inputs.append(("e", ("enum",)))
        elif x == "pe":
            self.need_E = True
            self.inputs.append(("pe", ("pe",) + self.rr(3)))
        elif x == "me":
            self.need_E = True
            self.inputs.append(("me", ("me",)))
        elif x == "mp":
            self.ensure_pt()
            self.inputs.append(("mp", ("mp",)))
        elif x == "wset":
            n = r.choice([65, 70, 100, 130])
            alpha = sorted(set([0, 63, 64, n - 1] if r.random() < 0.5 else r.sample(range(n), 4)))
            self.inputs.append(("w", ("wset", n, tuple(alpha))))
        elif x == "opt":
            self.inputs.append(("o", ("opt",) + self.rr()))
        elif x == "var":
            self.inputs.append(("vi", ("var",) + self.rr()))
        elif x == "big":
            b = r.choice([1000, 70000, 1 << 20, (1 << 30) - 1])
            nm = "g" if not any(n == "g" for n, _ in self.inputs) else "h"
            self.inputs.append((nm, ("big", b, (0, 1, b - 1, b))))

    def kinds(self, *ks):
        return [(n, k) for (n, k) in self.inputs if k[0] in ks]

    def leaf(self, d=3):
        r = self.r
        ch = []
        for (n, k) in self.inputs:
            t = k[0]
            if t in ("range", "int", "big"):
                ch.append((f"self.{n}", lambda e, n=n: e[n]))
            elif t == "set":
                ch.append((f"self.{n}.len()", lambda e, n=n: len(e[n])))
                c = self.const()
                for m, f in (("min", min), ("max", max)):
                    ch.append((f"(if self.{n}.len() > 0 {{ self.{n}.{m}() }} else {{ {c[0]} }})",
                               lambda e, n=n, f=f, c=c: f(e[n]) if e[n] else c[1](e)))
            elif t == "wset":
                ch.append((f"self.{n}.len()", lambda e, n=n: len(e[n])))
            elif t == "seq":
                c = self.const()
                ch.append((f"self.{n}.len()", lambda e, n=n: len(e[n])))
                ch.append((f"(if self.{n}.len() > 0 {{ self.{n}[0] }} else {{ {c[0]} }})",
                           lambda e, n=n, c=c: e[n][0] if e[n] else c[1](e)))
                ch.append((f"(if self.{n}.len() > 0 {{ self.{n}[self.{n}.len() - 1] }} else {{ {c[0]} }})"
                           if not self.uint else f"self.{n}.len()",
                           (lambda e, n=n, c=c: e[n][-1] if e[n] else c[1](e)) if not self.uint
                           else (lambda e, n=n: len(e[n]))))
            elif t == "pt":
                (xlo, xhi), (ylo, yhi) = k[1], k[2]
                ch.append((f"self.{n}.x", lambda e, n=n: e[n][0]))
                ch.append((f"self.{n}.y", lambda e, n=n: e[n][1]))
                if d > 0:
                    sub = self.expr(3)  # may leave Pt.x's range: the engine keeps it
                    ch.append((f"(if self.{n}.y > {ylo} {{ self.{n} }} else {{ Pt {{ x: {sub[0]}, y: {ylo} }} }}).x",
                               lambda e, n=n, sub=sub, ylo=ylo: e[n][0] if e[n][1] > ylo else sub[1](e)))
            elif t == "map":
                c = self.const()
                key = r.randint(0, 1)
                ch.append((f"self.{n}.len()", lambda e, n=n: len(e[n])))
                ch.append((f"(if self.{n}.contains_key({key}) {{ self.{n}[{key}] }} else {{ {c[0]} }})",
                           lambda e, n=n, key=key, c=c: e[n][key] if key in e[n] else c[1](e)))
            elif t == "pe":
                c = self.const()
                ch.append((f"self.{n}.k", lambda e, n=n: e[n][1]))
                j = r.randrange(self.nE)
                ch.append((f"(if self.{n}.e == E{j} {{ self.{n}.k }} else {{ {c[0]} }})",
                           lambda e, n=n, j=j, c=c: e[n][1] if e[n][0] == j else c[1](e)))
            elif t == "me":
                ch.append((f"self.{n}.len()", lambda e, n=n: len(e[n])))
            elif t == "mp":
                (xlo, xhi), (ylo, yhi) = self.pt
                key = r.randint(0, 1)
                c = self.const()
                ch.append((f"self.{n}.len()", lambda e, n=n: len(e[n])))
                ch.append((f"(if self.{n}.contains_key({key}) {{ self.{n}[{key}].x }} else {{ {c[0]} }})",
                           lambda e, n=n, key=key, c=c: e[n][key][0] if key in e[n] else c[1](e)))
                if d > 0:
                    sub = self.expr(3)
                    ch.append((f"(if self.{n}.contains_key({key}) {{ self.{n}[{key}] }} else {{ Pt {{ x: {sub[0]}, y: {ylo} }} }}).x",
                               lambda e, n=n, key=key, sub=sub: e[n][key][0] if key in e[n] else sub[1](e)))
            elif t == "opt":
                c = self.const()
                ch.append((f"(match self.{n} {{ Some(v) => v, None => {c[0]} }})",
                           lambda e, n=n, c=c: c[1](e) if e[n] is None else e[n]))
            elif t == "var":
                c = self.const()
                ch.append((f"(match self.{n} {{ VIVal(x) => x, VINil => {c[0]} }})",
                           lambda e, n=n, c=c: c[1](e) if e[n] is None else e[n]))
        if self.w is not None:
            ch.append((self.w, lambda e: e["$w"]))
        ch.append(self.const())
        return r.choice(ch)

    def cond(self, d):
        r = self.r
        opts = ["cmp"] * 4
        if self.kinds("enum", "pe", "me"):
            opts.append("enum")
        if self.kinds("wset"):
            opts.append("win")
        how = r.choice(opts)
        if how == "enum":
            n, k = r.choice(self.kinds("enum", "pe", "me"))
            j = r.randrange(self.nE)
            eq = r.choice(["==", "!="])
            same = (lambda x, y: x == y) if eq == "==" else (lambda x, y: x != y)
            if k[0] == "enum":
                return (f"self.{n} {eq} E{j}", lambda e, n=n, j=j, same=same: same(e[n], j))
            if k[0] == "pe":
                return (f"self.{n}.e {eq} E{j}", lambda e, n=n, j=j, same=same: same(e[n][0], j))
            key = r.randint(0, 1)
            return (f"(self.{n}.contains_key({key}) && self.{n}[{key}] {eq} E{j})",
                    lambda e, n=n, key=key, j=j, same=same: key in e[n] and same(e[n][key], j))
        if how == "win":
            n, k = r.choice(self.kinds("wset"))
            x = r.choice(k[2])
            return (f"{x} in self.{n}", lambda e, n=n, x=x: x in e[n])
        a, b = self.expr(d + 1), self.expr(d + 1)
        op = r.choice(["<", "<=", "==", "!=", ">", ">="])
        f = {"<": lambda x, y: x < y, "<=": lambda x, y: x <= y, "==": lambda x, y: x == y,
             "!=": lambda x, y: x != y, ">": lambda x, y: x > y, ">=": lambda x, y: x >= y}[op]

        def ev(e, a=a, b=b, f=f):
            x = a[1](e)
            if x is ERR:
                return ERR
            y = b[1](e)
            return ERR if y is ERR else f(x, y)
        return (f"{a[0]} {op} {b[0]}", ev)

    def expr(self, d=0):
        r = self.r
        if d >= 3 or r.random() < 0.25:
            return self.leaf(3 - d)
        c = r.random()
        if c < 0.50:
            op = r.choice(U3_OPS if self.uint else ALL_OPS)
            a, b = self.expr(d + 1), self.expr(d + 1)
            if op in "/%" and r.random() < 0.9:
                k = r.choice([1, 2, 3])
                b0 = b
                b = (f"(if {b0[0]} == 0 {{ {k} }} else {{ {b0[0]} }})",
                     lambda e, b0=b0, k=k: ERR if b0[1](e) is ERR else (k if b0[1](e) == 0 else b0[1](e)))
            f = {"+": lambda x, y: x + y, "-": lambda x, y: x - y, "*": lambda x, y: x * y,
                 "/": tdiv, "%": trem}[op]

            def ev(e, a=a, b=b, f=f):
                x = a[1](e)
                if x is ERR:
                    return ERR
                y = b[1](e)
                return ERR if y is ERR else f(x, y)
            return (f"({a[0]} {op} {b[0]})", ev)
        if c < 0.60 and not self.uint:
            a = self.expr(d + 1)
            return (f"(0 - {a[0]})", lambda e, a=a: ERR if a[1](e) is ERR else -a[1](e))
        if c < 0.82:
            cc, t, o = self.cond(d + 1), self.expr(d + 1), self.expr(d + 1)

            def ev(e, cc=cc, t=t, o=o):
                cv = cc[1](e)
                if cv is ERR:
                    return ERR
                return t[1](e) if cv else o[1](e)
            return (f"(if {cc[0]} {{ {t[0]} }} else {{ {o[0]} }})", ev)
        v = f"v{d}{r.randint(0, 99)}"
        val, body = self.expr(d + 1), self.expr(d + 1)
        use = r.choice(["+", "*"] if self.uint else ["+", "-", "*"])
        fu = {"+": lambda x, y: x + y, "-": lambda x, y: x - y, "*": lambda x, y: x * y}[use]

        def ev(e, val=val, body=body, fu=fu):
            x = val[1](e)
            if x is ERR:
                return ERR
            y = body[1](e)
            return ERR if y is ERR else fu(x, y)
        return (f"(if true {{ let {v} = {val[0]}; {v} {use} {body[0]} }} else {{ 0 }})", ev)

    def eexpr(self, d=0):
        """An expression of the enum E (variants E0..E{n-1}, compared as their indices)."""
        r = self.r
        if d >= 3 or r.random() < 0.3:
            ch = []
            j = r.randrange(self.nE)
            ch.append((f"E{j}", lambda e, j=j: j))
            for (n, k) in self.inputs:
                if k[0] == "enum":
                    ch.append((f"self.{n}", lambda e, n=n: e[n]))
                elif k[0] == "pe":
                    ch.append((f"self.{n}.e", lambda e, n=n: e[n][0]))
                    if d < 3:
                        sub = self.eexpr(3)
                        ch.append((f"(if self.{n}.k > {k[1]} {{ self.{n} }} else {{ PE {{ e: {sub[0]}, k: {k[1]} }} }}).e",
                                   lambda e, n=n, sub=sub, lo=k[1]: e[n][0] if e[n][1] > lo else sub[1](e)))
                elif k[0] == "me":
                    key, j2 = r.randint(0, 1), r.randrange(self.nE)
                    ch.append((f"(if self.{n}.contains_key({key}) {{ self.{n}[{key}] }} else {{ E{j2} }})",
                               lambda e, n=n, key=key, j2=j2: e[n][key] if key in e[n] else j2))
            return r.choice(ch)
        if r.random() < 0.75:
            cc, t, o = self.cond(d + 1), self.eexpr(d + 1), self.eexpr(d + 1)

            def ev(e, cc=cc, t=t, o=o):
                cv = cc[1](e)
                if cv is ERR:
                    return ERR
                return t[1](e) if cv else o[1](e)
            return (f"(if {cc[0]} {{ {t[0]} }} else {{ {o[0]} }})", ev)
        v = f"ev{d}{r.randint(0, 99)}"
        val = self.eexpr(d + 1)
        return (f"(if true {{ let {v} = {val[0]}; {v} }} else {{ E0 }})", val[1])

    def domain(self, k):
        t = k[0]
        if t in ("range", "int"):
            return list(range(k[1], k[2] + 1))
        if t == "big":
            return sorted(set(k[2]))
        if t == "set":
            el = list(range(k[1], k[2] + 1))
            return [frozenset(x for i, x in enumerate(el) if m >> i & 1) for m in range(1 << len(el))]
        if t == "wset":
            el = k[2]
            return [frozenset(x for i, x in enumerate(el) if m >> i & 1) for m in range(1 << len(el))]
        if t == "seq":
            vals = list(range(k[1], k[2] + 1))
            out = [()]
            for n in range(1, k[3] + 1):
                out += list(product(vals, repeat=n))
            return out
        if t == "pt":
            return [(x, y) for x in range(k[1][0], k[1][1] + 1) for y in range(k[2][0], k[2][1] + 1)]
        if t in ("map", "me", "mp"):
            if t == "map":
                vals = list(range(k[1], k[2] + 1))
            elif t == "me":
                vals = list(range(self.nE))
            else:
                (xlo, xhi), (ylo, yhi) = self.pt
                vals = [(x, y) for x in range(xlo, xhi + 1) for y in range(ylo, yhi + 1)]
            out = []
            for v0 in [None] + vals:
                for v1 in [None] + vals:
                    m = {}
                    if v0 is not None:
                        m[0] = v0
                    if v1 is not None:
                        m[1] = v1
                    out.append(m)
            return out
        if t == "enum":
            return list(range(self.nE))
        if t == "pe":
            return [(j, x) for j in range(self.nE) for x in range(k[1], k[2] + 1)]
        if t in ("opt", "var"):
            return [None] + list(range(k[1], k[2] + 1))
        raise ValueError(k)

    def ty(self, k):
        t = k[0]
        if t in ("range", "big"):
            return f"{k[1]}..={k[2]}" if t == "range" else f"0..={k[1]}"
        return {"int": "Int", "set": f"Set<{k[1]}..={k[2]}>" if t == "set" else "",
                "wset": f"Set<0..={k[1] - 1}>" if t == "wset" else "",
                "seq": f"Seq<{k[1]}..={k[2]}>" if t == "seq" else "", "pt": "Pt",
                "map": f"Map<0..=1, {k[1]}..={k[2]}>" if t == "map" else "", "enum": "E",
                "pe": "PE", "me": "Map<0..=1, E>", "mp": "Map<0..=1, Pt>",
                "opt": f"Option<{k[1]}..={k[2]}>" if t == "opt" else "", "var": "VI"}[t]

    def init_val(self, k):
        t = k[0]
        if t in ("range", "int"):
            return str(max(k[1], min(0, k[2])))
        if t == "big":
            return "0"
        return {"set": "{}", "wset": "{}", "seq": "[]", "map": "{}", "me": "{}", "mp": "{}",
                "pt": "Pt { x: %d, y: %d }" % (self.pt[0][0], self.pt[1][0]) if self.pt else "",
                "enum": "E0", "pe": f"PE {{ e: E0, k: {k[1]} }}" if t == "pe" else "",
                "opt": "None", "var": "VINil"}[t]

    def init_py(self, k):
        t = k[0]
        if t in ("range", "int"):
            return max(k[1], min(0, k[2]))
        if t == "big":
            return 0
        return {"set": frozenset(), "wset": frozenset(), "seq": (), "map": {}, "me": {}, "mp": {},
                "pt": (self.pt[0][0], self.pt[1][0]) if self.pt else None, "enum": 0,
                "pe": (0, k[1]) if t == "pe" else None, "opt": None, "var": None}[t]

    def setters(self, n, k):
        t = k[0]
        allE = "{" + ", ".join(f"E{j}" for j in range(self.nE)) + "}"
        if t in ("range", "int"):
            return [f"action set_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: v }} }}"]
        if t == "big":
            return [f"action set_{n}(self) -> State {{ let v = one_of({{{', '.join(map(str, sorted(set(k[2]))))}}}); Self {{ ..self, {n}: v }} }}"]
        if t == "set":
            return [f"action add_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n} | {{v}} }} }}",
                    f"action del_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n} - {{v}} }} }}"]
        if t == "wset":
            al = "{" + ", ".join(map(str, k[2])) + "}"
            return [f"action add_{n}(self) -> State {{ let v = one_of({al}); Self {{ ..self, {n}: self.{n} | {{v}} }} }}",
                    f"action del_{n}(self) -> State {{ let v = one_of({al}); Self {{ ..self, {n}: self.{n} - {{v}} }} }}"]
        if t == "seq":
            return [f"action push_{n}(self) -> State {{ require self.{n}.len() < {k[3]}; let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n}.push(v) }} }}",
                    f"action pop_{n}(self) -> State {{ require self.{n}.len() > 0; Self {{ ..self, {n}: self.{n}.tail() }} }}"]
        if t == "pt":
            return [f"action setx_{n}(self) -> State {{ let v = one_of({k[1][0]}..={k[1][1]}); Self {{ ..self, {n}: Pt {{ ..self.{n}, x: v }} }} }}",
                    f"action sety_{n}(self) -> State {{ let v = one_of({k[2][0]}..={k[2][1]}); Self {{ ..self, {n}: Pt {{ ..self.{n}, y: v }} }} }}"]
        if t == "map":
            return [f"action put_{n}(self) -> State {{ let key = one_of(0..=1); let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: self.{n}.update(key, v) }} }}",
                    f"action rm_{n}(self) -> State {{ let key = one_of(0..=1); Self {{ ..self, {n}: self.{n}.remove(key) }} }}"]
        if t == "me":
            return [f"action put_{n}(self) -> State {{ let key = one_of(0..=1); let v = one_of({allE}); Self {{ ..self, {n}: self.{n}.update(key, v) }} }}",
                    f"action rm_{n}(self) -> State {{ let key = one_of(0..=1); Self {{ ..self, {n}: self.{n}.remove(key) }} }}"]
        if t == "mp":
            (xlo, xhi), (ylo, yhi) = self.pt
            return [f"action put_{n}(self) -> State {{ let key = one_of(0..=1); let x = one_of({xlo}..={xhi}); let y = one_of({ylo}..={yhi}); Self {{ ..self, {n}: self.{n}.update(key, Pt {{ x: x, y: y }}) }} }}",
                    f"action rm_{n}(self) -> State {{ let key = one_of(0..=1); Self {{ ..self, {n}: self.{n}.remove(key) }} }}"]
        if t == "enum":
            return [f"action set_{n}(self) -> State {{ let v = one_of({allE}); Self {{ ..self, {n}: v }} }}"]
        if t == "pe":
            return [f"action sete_{n}(self) -> State {{ let v = one_of({allE}); Self {{ ..self, {n}: PE {{ ..self.{n}, e: v }} }} }}",
                    f"action setk_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: PE {{ ..self.{n}, k: v }} }} }}"]
        if t == "opt":
            return [f"action some_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: Some(v) }} }}",
                    f"action none_{n}(self) -> State {{ Self {{ ..self, {n}: None }} }}"]
        if t == "var":
            return [f"action val_{n}(self) -> State {{ let v = one_of({k[1]}..={k[2]}); Self {{ ..self, {n}: VIVal(v) }} }}",
                    f"action nil_{n}(self) -> State {{ Self {{ ..self, {n}: VINil }} }}"]
        raise ValueError(k)


def model2(seed):
    r = random.Random(seed * 7919 + 13)
    g = Gen2(r)
    g.make_inputs()
    targets = ["range", "range", "map", "seq", "int", "enum", "struct", "tuple", "option", "variant"]
    if g.uint:
        targets = ["uint", "uint", "uint", "range", "enum"]
    target = r.choice(targets)
    if target == "enum" and not g.kinds("enum", "pe", "me"):
        g.add_input(r.choice(["enum", "pe", "me"]))
    g.need_E = g.need_E or target == "enum"
    shapes = ["W0", "W1", "W3", "W4"] if target in ("range", "int", "uint", "enum") else (
        ["W0", "W1"] if target not in ("map", "seq") else ["W0"])
    shape = r.choice(shapes)
    wlo, whi = (0, r.randint(1, 3)) if g.uint else (lambda lo: (lo, lo + r.randint(1, 3)))(r.randint(-2, 1))
    if shape == "W4":
        g.w = "w"
    gen = g.eexpr if target == "enum" else g.expr
    e1 = gen()
    e2 = gen() if shape == "W3" else None
    c3 = g.cond(1) if shape == "W3" else None
    doms = [(n, g.domain(k)) for (n, k) in g.inputs]
    if shape == "W4":
        doms.append(("$w", list(range(wlo, whi + 1))))
    size = 1
    for _, d in doms:
        size *= len(d)
    if size > 40000:
        return None
    vals, errs = set(), 0
    for combo in product(*[d for (_, d) in doms]):
        env = {n: v for (n, _), v in zip(doms, combo)}
        if shape == "W3":
            cv = c3[1](env)
            v = ERR if cv is ERR else (e1[1](env) if cv else e2[1](env))
        else:
            v = e1[1](env)
        if v is ERR:
            errs += 1
        else:
            vals.add(v)
    if not vals:
        return None
    tlo, thi = min(vals), max(vals)
    if target != "enum" and (thi - tlo > (1 << 30) or max(abs(tlo), abs(thi)) > (1 << 40)):
        return None
    d1 = d2 = 0
    if target not in ("int", "uint", "enum") and thi - tlo >= 2:
        d1, d2 = r.choice([(0, 0), (1, 0), (0, 1), (1, 1)])
    lo, hi = tlo + d1, thi - d2
    scale = 1
    if target == "int":
        mag = max(abs(tlo), abs(thi), 1)
        if r.random() < 0.6:
            scale = max(1, r.choice([32, 128, 32768]) // mag + r.choice([-1, 0, 1]))
    if target == "uint" and (tlo < 0):
        return None
    tinit = max(lo, min(0, hi))
    decl = []
    if g.need_E:
        decl.append("type E = " + " ".join(f"| E{j}" for j in range(g.nE)))
    if g.pt:
        (xlo, xhi), (ylo, yhi) = g.pt
        decl.append(f"struct Pt {{ x: {xlo}..={xhi}, y: {ylo}..={yhi} }}")
    for (n, k) in g.inputs:
        if k[0] == "pe":
            decl.append(f"struct PE {{ e: E, k: {k[1]}..={k[2]} }}")
        if k[0] == "var":
            decl.append(f"type VI = | VINil | VIVal({k[1]}..={k[2]})")
    wrap = lambda x: x
    tty, tval, inv = f"{lo}..={hi}", str(tinit), "true"
    if target == "struct":
        decl.append(f"struct Tg {{ v: {lo}..={hi}, f: Bool }}")
        tty, tval, wrap = "Tg", f"Tg {{ v: {tinit}, f: false }}", lambda x: f"Tg {{ v: {x}, f: true }}"
    elif target == "tuple":
        tty, tval, wrap = f"({lo}..={hi}, Bool)", f"({tinit}, false)", lambda x: f"({x}, true)"
    elif target == "option":
        tty, tval, wrap = f"Option<{lo}..={hi}>", "None", lambda x: f"Some({x})"
    elif target == "variant":
        decl.append(f"type TV = | TNil | TVal({lo}..={hi})")
        tty, tval, wrap = "TV", "TNil", lambda x: f"TVal({x})"
    elif target == "enum":
        tty, tval = "E", "E0"
    elif target in ("int", "uint"):
        tty, tval = "Int", "0"
        if scale != 1:
            wrap = lambda x, s=scale: f"{x} * {s}"
        inv = f"self.t >= {min(0, tlo * scale)} && self.t <= {max(0, thi * scale)}" if not g.uint else \
            f"self.t <= {max(0, thi * scale)}"
    rt = "E" if target == "enum" else "Int"
    fns = [f"    fn val(self) -> {rt} {{ {e1[0]} }}"] if shape != "W4" else \
        [f"    fn valw(self, w: Int) -> {rt} {{ {e1[0]} }}"]
    if shape == "W3":
        fns += [f"    fn val2(self) -> {rt} {{ {e2[0]} }}", f"    fn c3(self) -> Bool {{ {c3[0]} }}"]
    if target == "map":
        key = f"if self.val() > {tlo} {{ 1 }} else {{ 0 }}"
        write = f"Self {{ ..self, t: self.t.update({key}, self.val()) }}"
        tty, tval = f"Map<0..=1, {lo}..={hi}>", "{}"
    elif target == "seq":
        write = "Self { ..self, t: if self.t.len() > 0 { self.t.tail().push(self.val()) } else { self.t.push(self.val()) } }"
        tty, tval = f"Seq<{lo}..={hi}>", "[]"
    elif shape == "W0":
        write = f"Self {{ ..self, t: {wrap('self.val()')} }}"
    elif shape == "W1":
        write = f"let v = self.val(); Self {{ ..self, t: {wrap('v')} }}"
    elif shape == "W3":
        write = f"if self.c3() {{ Self {{ ..self, t: {wrap('self.val()')} }} }} else {{ Self {{ ..self, t: {wrap('self.val2()')} }} }}"
    else:
        write = f"let w = one_of({wlo}..={whi}); Self {{ ..self, t: {wrap('self.valw(w)')} }}"
    lines = decl + ["struct State { " + ", ".join([f"{n}: {g.ty(k)}" for (n, k) in g.inputs] + [f"t: {tty}"]) + " }",
                    "impl State {"]
    inits = ", ".join(f"{n}: {g.init_val(k)}" for (n, k) in g.inputs)
    lines.append(f"    action init() -> State {{ State {{ {inits}, t: {tval} }} }}")
    calls = []
    for (n, k) in g.inputs:
        for a_ in g.setters(n, k):
            lines.append("    " + a_)
            calls.append("self." + a_.split("action ")[1].split("(")[0] + "()")
    lines += fns
    lines.append(f"    action write(self) -> State {{ {write} }}")
    calls.append("self.write()")
    lines.append("    action next(self) -> State { any { " + ", ".join(calls) + " } }")
    lines.append(f"    fn inv(self) -> Bool {{ {inv} }}")
    cons = []
    for (n, k) in g.inputs:
        if k[0] == "int":
            lines.append(f"    fn bound_{n}(self) -> Bool {{ self.{n} >= {k[1]} && self.{n} <= {k[2]} }}")
            cons.append(f"State::bound_{n}")
    if target == "seq":
        lines.append("    fn tlen(self) -> Bool { self.t.len() <= 1 }")
        cons.append("State::tlen")
    lines.append("}")
    m = "model m { init = State::init; next = State::next; invariants = [State::inv];"
    if cons:
        m += f" constraints = [{', '.join(cons)}];"
    m += " deadlock = false; }"
    lines.append(m)
    meta = {"gen": 2, "target": target, "shape": shape, "uint": g.uint, "big": g.big,
            "inputs": [k[0] for (_, k) in g.inputs], "true": [tlo, thi], "field": [lo, hi],
            "scale": scale, "errs": errs, "size": size}
    return "\n".join(lines) + "\n", meta


def coverage(prefix, int_bits):
    """How the dumped MSL emits the `write` action: `checks`, its range and overflow checks
    (around a write_bits, or packing an Option, variant, struct or tuple value), and `bare`, its
    writes of a scalar value with no check (the in-range form 2871dff emits), and whether the
    program runs in i32 mode. Packed composites (`_pk`) and Bool writes are not counted."""
    import glob
    files = sorted(glob.glob(prefix + ".*.metal"))
    main = [f for f in files if f.endswith(f".{int_bits}.metal")]
    if not main:
        return None
    src = open(main[0]).read()
    mode = "i32" if "typedef int32_t Val;" in src else "i64"
    checks = bare = 0
    lines = src.splitlines()
    i = 0
    while i < len(lines):
        if lines[i].startswith("// action") and lines[i].endswith("State::write"):
            j = i + 1
            while j < len(lines) and lines[j] != "}":
                ln = lines[j]
                if "flags |= FLAG_RANGE_VIOL" in ln or "flags |= FLAG_OVERFLOW" in ln:
                    checks += 1
                elif "write_bits(next" in ln and "uint(" in ln and "? 1u : 0u" not in ln \
                        and "uint(_pk" not in ln:
                    bare += 1
                j += 1
            i = j
        i += 1
    return {"mode": mode, "checks": checks, "bare": bare}


def kind(o):
    k = (o or "").split(":")[0].split("@")[0]
    return "error" if k == "eval_error" else k  # gpucheck's GPU rows say eval_error


def depth(o):
    """The depth of a violation: the engine names a type invariant `State.t: T`, the GPU `t`."""
    tail = (o or "").rsplit("@", 1)
    return tail[1] if len(tail) == 2 else None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    root = common.repo_root() or "."
    ap.add_argument("--gpucheck", default=os.environ.get("GPUCHECK", os.path.join(root, "target/release/examples/gpucheck")))
    ap.add_argument("--seeds", default="0:100")
    ap.add_argument("--backends", default="packed,metal")
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--out", default=None)
    ap.add_argument("--gen", type=int, choices=[1, 2], default=2,
                    help="generator: 2 (default, 16o) or 1 (the seeds of 16n and before)")
    a = ap.parse_args()
    out = common.out_dir("write_range_fuzz", a.out)
    work = os.path.join(out, "work")
    os.makedirs(work, exist_ok=True)
    lo, hi = (int(x) for x in a.seeds.split(":"))
    backends = a.backends.split(",")
    tally, bad = {}, 0
    for seed in range(lo, hi):
        made = model(seed) if a.gen == 1 else model2(seed)
        if made is None:
            tally["empty"] = tally.get("empty", 0) + 1
            continue
        src, meta = made
        path = os.path.join(work, f"wr_{seed}.spock")
        open(path, "w").write(src)
        prefix = os.path.join(work, f"msl_{seed}")
        cmd = [a.gpucheck, path, "--backends", "cpu," + a.backends]
        if a.gen == 2 and "packed" in backends:
            cmd += ["--dump-msl", prefix]
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=a.timeout)
        except subprocess.TimeoutExpired:
            tally["timeout"] = tally.get("timeout", 0) + 1
            continue
        rows = {}
        for line in p.stdout.splitlines():
            try:
                j = json.loads(line)
            except ValueError:
                continue
            rows[j.get("backend")] = j
        cpu = rows.get("cpu")
        if p.returncode not in (0, 1) or cpu is None or "outcome" not in cpu:
            tally["no-cpu"] = tally.get("no-cpu", 0) + 1
            if p.returncode < 0 or p.returncode > 1:
                bad += 1
                print(json.dumps({"seed": seed, "kind": "CRASH", "rc": p.returncode, "stderr": p.stderr[-300:]}), flush=True)
            else:
                # A spec the front end rejects is the generator's bug: keep it to fix that.
                tally["load-error"] = tally.get("load-error", 0) + 1
                print(json.dumps({"seed": seed, "kind": "LOAD", "stderr": (p.stderr or p.stdout)[-300:], "file": path}), flush=True)
            continue
        findings = []
        if a.gen == 2:
            for key in (f"target:{meta['target']}:{meta['shape']}", "uint" if meta["uint"] else None,
                        "big" if meta["big"] else None):
                if key:
                    tally[key] = tally.get(key, 0) + 1
            pk = rows.get("packed") or {}
            cov = coverage(prefix, pk.get("int_bits")) if "int_bits" in pk else None
            if cov:
                tally[f"mode:{cov['mode']}"] = tally.get(f"mode:{cov['mode']}", 0) + 1
                cls = ("elided" if cov["bare"] and not cov["checks"] else
                       "checked" if cov["checks"] and not cov["bare"] else
                       "both" if cov["checks"] else "none")
                narrowed = meta["field"] != meta["true"] and meta["target"] not in ("int", "uint", "enum")
                key = f"cov:{meta['target']}:{cls}:{'narrowed' if narrowed else 'exact'}"
                tally[key] = tally.get(key, 0) + 1
                meta["cov"] = cov
                if narrowed and cls == "elided":
                    # Some value the write can take is outside the field, and the write has no
                    # check: value_range claimed an interval inside the field (unsound).
                    findings.append(("msl", "elided", f"field {meta['field']} true {meta['true']}: no check"))
        for b in backends:
            g = rows.get(b)
            if g is None:
                continue
            if any(x in g for x in ("ineligible", "seed_done", "pack_error")):
                tally[f"{b}:fallback"] = tally.get(f"{b}:fallback", 0) + 1
                continue
            if "run_error" in g:
                findings.append((b, "run_error", g["run_error"][:200]))
                continue
            go = g.get("outcome", "")
            if go in ("overflow_32", "set_domain", "loop_budget"):
                tally[f"{b}:{go}"] = tally.get(f"{b}:{go}", 0) + 1
                continue
            pair = {kind(go), kind(cpu["outcome"])}
            if len(pair) == 2 and "error" in pair and pair & {"invariant", "property", "deadlock"}:
                # An evaluation error and a violation found expanding the same level: which one
                # comes first is the order of the search (gpu_fuzz.py doesn't count it either).
                tally[f"{b}:order"] = tally.get(f"{b}:order", 0) + 1
                continue
            if kind(go) != kind(cpu["outcome"]):
                findings.append((b, "verdict", f"{go} vs cpu {cpu['outcome']}"))
            elif kind(go) in ("invariant", "property", "deadlock") and depth(go) != depth(cpu["outcome"]):
                findings.append((b, "depth", f"{go} vs cpu {cpu['outcome']}"))
            elif kind(go) == "ok":
                gc = (g.get("distinct"), g.get("generated"), g.get("depth"))
                cc = (cpu.get("distinct"), cpu.get("generated"), cpu.get("depth"))
                if gc != cc:
                    findings.append((b, "counts", f"{gc} vs cpu {cc}"))
            tally[f"{b}:{kind(go)}"] = tally.get(f"{b}:{kind(go)}", 0) + 1
        tally[f"cpu:{kind(cpu['outcome'])}"] = tally.get(f"cpu:{kind(cpu['outcome'])}", 0) + 1
        tally[f"target:{meta['target']}"] = tally.get(f"target:{meta['target']}", 0) + 1
        if findings:
            bad += 1
            print(json.dumps({"seed": seed, "meta": meta, "findings": findings, "file": path}), flush=True)
        else:
            os.remove(path)
            for f in os.listdir(work):
                if f.startswith(f"msl_{seed}."):
                    os.remove(os.path.join(work, f))
    print(json.dumps({"tally": dict(sorted(tally.items())), "deviations": bad}), flush=True)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
