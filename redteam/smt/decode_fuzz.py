#!/usr/bin/env python3
"""Fuzzes the decoding of solver models into states: prove's counterexamples and --symbolic traces.

Each case is a spec with one deterministic step `go` from a fixed initial state. `go` sets
fields of many types (Int and atom sets, tuple sets, Int- and atom-keyed maps, sets nested in
maps, sequences and variant payloads) from random comprehensions, filters, set algebra and
updates over computed integers, products like (n + 7) * (n + 9) that are not literals in the
spec. The invariants `zero` (n == 0) and `pinned` (every field still has its initial value)
fail after the step, and pin prove's pre-state to the initial state, so the state after `go`
is known exactly: it is check's counterexample. Then:

  P2 DECODE-WRONG   prove's counterexample (its post-state) or --symbolic's last state differs
                    from the state check reaches
  P3 UNDECODED      prove or --symbolic found the violation but couldn't decode the state
                    (reported in the tally only: it is honest, not wrong)

Only DECODE-WRONG cases are kept, as case_<seed>.spock with the three states in a comment.

  python3 redteam/smt/decode_fuzz.py --seeds 0:200 --jobs 2
"""
import argparse, json, os, random, sys
import concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
from common import add_common_args, isolate_cache, no_triage, out_dir, run  # noqa: E402

FIELDS = [
    ("si", "Set<Int>", "{}"),
    ("sn", "Set<Node>", "{}"),
    ("st", "Set<(Node, Int)>", "{}"),
    ("mi", "Map<Int, Int>", "{}"),
    ("mn", "Map<Node, Int>", "{ x -> 0 for x: Node }"),
    ("ms", "Map<Node, Set<Int>>", "{ x -> {} for x: Node }"),
    ("qs", "Seq<Set<Int>>", "[]"),
    ("tg", "Tag", "Empty"),
]


class Gen:
    def __init__(self, rng):
        self.r = rng

    def num(self):
        """A computed integer: a product of shifted copies of n (n is 0 in the pre-state)."""
        k = self.r.choice([1, 1, 2, 2, 3])
        fs = [self.r.randint(2, 13) for _ in range(k)]
        s = " * ".join(f"(self.n + {f})" for f in fs)
        if self.r.random() < 0.3:
            s = f"{s} - {self.r.randint(0, 40)}"
        return s

    def int_set(self, depth=0):
        c = self.r.randint(0, 5 if depth < 2 else 1)
        if c == 0:
            return "{ " + ", ".join(self.num() for _ in range(self.r.randint(1, 3))) + " }"
        if c == 1:
            return "{ " + self.num() + " }"
        inner = self.int_set(depth + 1)
        if c == 2:
            return f"{{ k + {self.num()} for k in {inner} }}"
        if c == 3:
            return f"{{ k for k in {inner} if k > {self.r.randint(0, 60)} }}"
        if c == 4:
            op = self.r.choice(["|", "&", "-"])
            return f"({inner} {op} {self.int_set(depth + 1)})"
        return f"{{ k * {self.r.randint(2, 5)} for k in {inner} if k != {self.r.randint(0, 30)} }}"

    def node_set(self):
        return self.r.choice([
            "{ x for x: Node }",
            "{ x for x: Node if self.n == 0 }",
            "{ x for x: Node if x != self.first() }",
            "{ self.first() }",
            "{ x for x: Node if self.mn[x] == 0 }",
        ])

    def field_value(self, name):
        if name == "si":
            return self.int_set()
        if name == "sn":
            return self.node_set()
        if name == "st":
            return self.r.choice([
                f"{{ (x, {self.num()}) for x: Node }}",
                f"{{ (x, {self.num()}) for x in {self.node_set()} }}",
            ])
        if name == "mi":
            return self.r.choice([
                f"{{ k -> k for k in {self.int_set()} }}",
                f"self.mi.update({self.num()}, {self.num()})",
                f"{{ k -> {self.num()} for k in {self.int_set()} }}",
            ])
        if name == "mn":
            return self.r.choice([
                f"{{ x -> {self.num()} for x: Node }}",
                f"self.mn.update(self.first(), {self.num()})",
            ])
        if name == "ms":
            return self.r.choice([
                f"self.ms.update(self.first(), {self.int_set()})",
                f"{{ x -> {self.int_set()} for x: Node }}",
            ])
        if name == "qs":
            return f"[{self.int_set()}]"
        if name == "tg":
            return self.r.choice([f"Many({self.int_set()})", f"Nodes({self.node_set()})"])
        raise ValueError(name)

    def spec(self):
        chosen = [f for f in FIELDS if self.r.random() < 0.5] or [self.r.choice(FIELDS)]
        fields = "\n".join(f"    {n}: {t}," for n, t, _ in FIELDS)
        init = ", ".join(f"{n}: {v}" for n, _, v in FIELDS)
        upd = ", ".join(f"{n}: {self.field_value(n)}" for n, _, _ in chosen)
        pinned = " && ".join(f"self.{n} == {v}" for n, _, v in FIELDS)
        return f"""type Node;
type Tag = | Empty | Many(Set<Int>) | Nodes(Set<Node>)

struct State {{
    n: 0..=1,
{fields}
}}

impl State {{
    action init() -> State {{
        State {{ n: 0, {init} }}
    }}

    fn first(self) -> Node {{
        choose x: Node {{ true }}
    }}

    action go(self) -> State {{
        require self.n == 0;
        State {{ ..self, n: 1, {upd} }}
    }}

    fn zero(self) -> Bool {{
        self.n == 0
    }}

    fn pinned(self) -> Bool {{
        {pinned}
    }}
}}

model m {{ type Node = {{a, b, c}}; init = State::init; next = State::go; invariants = [State::zero, State::pinned]; deadlock = false; }}
""", [n for n, _, _ in chosen]


def state_after(a, path):
    code, out, err = run([a.spock, "check", path, "--json", "--no-cache"], a.timeout)
    try:
        d = json.loads(out)
    except ValueError:
        return None, (err.strip().splitlines() or ["?"])[0]
    t = d.get("trace") or []
    if d["outcome"]["kind"] != "invariant" or len(t) != 2:
        return None, f"check: {d['outcome']}"
    return t[1]["state"], None


def prove_post(a, path):
    code, out, err = run([a.spock, "prove", path, "--json", "--timeout", "10", "--workers", "1"] + no_triage(a.spock),
                         a.timeout)
    try:
        d = json.loads(out)
    except ValueError:
        return "error", (err.strip().splitlines() or ["?"])[0]
    posts = [f.get("post") for f in d.get("failures") or [] if f.get("label") == "State::go preserves State::zero"]
    if not posts:
        return "error", f"prove: {d['outcome']}"
    return (posts[0]["state"] if posts[0] else None), None


def sym_last(a, path):
    code, out, err = run([a.spock, "check", path, "--symbolic", "--depth", "2", "--json",
                          "--timeout", "10"], a.timeout)
    try:
        d = json.loads(out)
    except ValueError:
        return "error", (err.strip().splitlines() or ["?"])[0]
    t = d.get("trace") or []
    if d["outcome"]["kind"] != "invariant":
        return "error", f"symbolic: {d['outcome']}"
    return (t[-1]["state"] if len(t) == 2 else None), None


def one(a, seed):
    g = Gen(random.Random(seed))
    src, chosen = g.spec()
    path = os.path.join(a.work, f"case_{seed}.spock")
    open(path, "w").write(src)
    want, why = state_after(a, path)
    if want is None:
        os.remove(path)
        return seed, "skipped", why, None
    got = {"prove": prove_post(a, path), "symbolic": sym_last(a, path)}
    wrong = {k: v for k, (v, _) in got.items() if isinstance(v, dict) and v != want}
    undecoded = [k for k, (v, _) in got.items() if v is None]
    errors = {k: e for k, (v, e) in got.items() if v == "error"}
    if wrong:
        keep = os.path.join(a.out, f"case_{seed}.spock")
        note = "// check:    " + json.dumps(want) + "\n" + "".join(
            f"// {k + ':':10} {json.dumps(v)}\n" for k, v in wrong.items())
        open(keep, "w").write(note + src)
        os.remove(path)
        diff = {k: sorted(f for f in want if v.get(f) != want[f]) for k, v in wrong.items()}
        return seed, "P2 DECODE-WRONG", diff, keep
    os.remove(path)
    if errors:
        return seed, "error", errors, None
    return seed, ("P3 UNDECODED " + "+".join(undecoded)) if undecoded else "ok", None, None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    add_common_args(ap, "decode_fuzz")
    ap.add_argument("--seeds", default="0:100", help="FROM:TO (default 0:100)")
    ap.add_argument("--timeout", type=int, default=120, help="seconds per spock run")
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    isolate_cache()
    a.out = out_dir("decode_fuzz", a.out)
    a.work = os.path.join(a.out, "work")
    os.makedirs(a.work, exist_ok=True)
    lo, hi = map(int, a.seeds.split(":"))
    tally = {}
    found = 0
    with open(os.path.join(a.out, "results.jsonl"), "w") as res, cf.ThreadPoolExecutor(a.jobs) as ex:
        for seed, kind, detail, keep in ex.map(lambda s: one(a, s), range(lo, hi)):
            tally[kind] = tally.get(kind, 0) + 1
            if kind.startswith("P2"):
                found += 1
                print(f"{kind}: seed {seed}: fields {detail} ({keep})", flush=True)
                res.write(json.dumps({"seed": seed, "finding": kind, "fields": detail, "spec": keep}) + "\n")
            elif kind == "error":
                res.write(json.dumps({"seed": seed, "error": detail}) + "\n")
    print(json.dumps(tally))
    sys.exit(1 if found else 0)


if __name__ == "__main__":
    main()
