#!/usr/bin/env python3
"""Fuzzes prove's CTI triage (04741d3) on CTIs whose pre-state is reachable, at a known depth.

Each case is a bound spec with K + 1 deterministic steps from a fixed initial state, K in
0..=--max-phases: `p1`..`pK`, enabled at n == 0..K-1, then `go`, enabled at n == K. Each step
sets random fields (decode_fuzz.py's generator: Int and atom sets, tuple sets, Int- and
atom-keyed maps, sets in maps, sequences, variant payloads) from comprehensions and updates
over computed integers. A draft with `pinned = true` gives check's behavior to `zero`
(n <= K) failing; the final spec's `pinned` fixes every field at n == 0..K to that behavior's
values, as literals (atoms through the bound constants NA, NB, NC). So prove's counterexample
to "State::go preserves State::zero" starts in the state reached after K steps, and the
triage has to find it there. A quarter of the cases add a state constraint (n <= K) and a
quarter a step constraint (next.n <= K) that `go`'s step fails: check still reaches and checks
that state (it only doesn't explore it; RFD0001, as TLC's CONSTRAINT and ACTION_CONSTRAINT),
so the verdict is the same:

  P2 TRIAGE-FALSE-UNREACHABLE  the triage says the pre-state is unreachable within >= K steps
  P2 TRIAGE-WRONG-DEPTH        it says reachable, in other than K steps
  P2 TRIAGE-WITNESS-WRONG      its witness isn't check's behavior (states or actions)
  P2 DECODE-WRONG              prove's pre- or post-state, or --symbolic's trace (--depth K+1),
                               isn't check's
  P3 TRIAGE-NO-VERDICT         the pre- and post-states decoded, and the triage gave no verdict
  P3 TRIAGE-TIMEOUT            unreachable within fewer than K steps (a per-depth timeout)

Only P2 cases are kept, as case_<seed>.spock with check's behavior in a comment. P3s and
UNDECODED are tallied.

  python3 redteam/smt/triage_fuzz.py --seeds 0:100 --jobs 2
"""
import argparse, json, os, random, sys
import concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, HERE)
from common import add_common_args, isolate_cache, out_dir, run  # noqa: E402
from decode_fuzz import FIELDS, Gen  # noqa: E402

TYPES = {n: t for n, t, _ in FIELDS}
CONSTRAINTS = {"none": "", "state": " constraints = [State::cons];",
               "step": " step_constraints = [State::scons];"}
ATOM = {"a": "NA", "b": "NB", "c": "NC"}


def lit(ty, v):
    """A spock literal for JSON value `v` of type `ty` (the field types in FIELDS)."""
    ty = ty.strip()
    if ty == "Int":
        return str(v)
    if ty == "Node":
        return ATOM[v]
    if ty == "(Node, Int)":
        return f"({lit('Node', v[0])}, {lit('Int', v[1])})"
    if ty.startswith("Set<"):
        inner = ty[4:-1]
        return "{" + ", ".join(lit(inner, e) for e in v) + "}"
    if ty.startswith("Seq<"):
        inner = ty[4:-1]
        return "[" + ", ".join(lit(inner, e) for e in v) + "]"
    if ty.startswith("Map<"):
        k, val = ty[4:-1].split(", ", 1)
        return "{" + ", ".join(f"{lit(k, a)} -> {lit(val, b)}" for a, b in v) + "}"
    if ty == "Tag":
        if v == "Empty":
            return "Empty"
        (ctor, payload), = v.items()
        return f"{ctor}({lit('Set<Int>' if ctor == 'Many' else 'Set<Node>', payload)})"
    raise ValueError(ty)


def spec(rng, k, pinned, cmode="none"):
    g = Gen(rng)
    fields = "\n".join(f"    {n}: {t}," for n, t, _ in FIELDS)
    init = ", ".join(f"{n}: {v}" for n, _, v in FIELDS)
    steps = []
    names = [f"p{i + 1}" for i in range(k)] + ["go"]
    for i, name in enumerate(names):
        chosen = [f for f in FIELDS if rng.random() < 0.4]
        upd = "".join(f", {n}: {g.field_value(n)}" for n, _, _ in chosen)
        steps.append(f"""    action {name}(self) -> State {{
        require self.n == {i};
        State {{ ..self, n: {i + 1}{upd} }}
    }}
""")
    calls = ", ".join(f"self.{n}()" for n in names)
    return f"""type Node;
const NA: Node;
const NB: Node;
const NC: Node;
type Tag = | Empty | Many(Set<Int>) | Nodes(Set<Node>)

struct State {{
    n: 0..={k + 1},
{fields}
}}

impl State {{
    action init() -> State {{
        State {{ n: 0, {init} }}
    }}

    fn first(self) -> Node {{
        choose x: Node {{ true }}
    }}

{"".join(steps)}
    action next(self) -> State {{
        any {{ {calls} }}
    }}

    fn zero(self) -> Bool {{
        self.n <= {k}
    }}

    fn pinned(self) -> Bool {{
        {pinned}
    }}

    fn cons(self) -> Bool {{
        self.n <= {k}
    }}

    fn scons(self, next: State) -> Bool {{
        next.n <= {k}
    }}
}}

model m {{ type Node = {{a, b, c}}; const NA = a; const NB = b; const NC = c; init = State::init; next = State::next; invariants = [State::zero, State::pinned];{CONSTRAINTS[cmode]} deadlock = false; }}
"""


def check_trace(a, path):
    code, out, err = run([a.spock, "check", path, "--json", "--no-cache"], a.timeout)
    try:
        d = json.loads(out)
    except ValueError:
        return None, (err.strip().splitlines() or ["?"])[0]
    if d["outcome"].get("name") != "State::zero":
        return None, f"check: {d['outcome']}"
    return [(s.get("action"), s["state"]) for s in d.get("trace") or []], None


def prove_failure(a, path):
    code, out, err = run([a.spock, "prove", path, "--json", "--timeout", "10", "--workers", "1"],
                         a.timeout)
    try:
        d = json.loads(out)
    except ValueError:
        return None, (err.strip().splitlines() or ["?"])[0]
    fs = [f for f in d.get("failures") or [] if f.get("label") == "State::go preserves State::zero"]
    if not fs:
        return None, f"prove: {d['outcome']}"
    return fs[0], None


def sym_trace(a, path, depth):
    code, out, err = run([a.spock, "check", path, "--symbolic", "--depth", str(depth), "--json",
                          "--timeout", "10"], a.timeout)
    try:
        d = json.loads(out)
    except ValueError:
        return "error"
    if d["outcome"].get("name") != "State::zero":
        return "error"
    t = d.get("trace") or []
    return [s["state"] for s in t] if t else None


def judge(k, want, f, sym):
    """Findings for one case: a list of (kind, detail)."""
    found, tally = [], []
    states = [s for _, s in want]
    pre = (f.get("pre") or {}).get("state")
    post = (f.get("post") or {}).get("state")
    if pre is not None and pre != states[k]:
        found.append(("P2 DECODE-WRONG", {"prove pre": pre}))
    if post is not None and post != states[k + 1]:
        found.append(("P2 DECODE-WRONG", {"prove post": post}))
    if isinstance(sym, list) and sym != states:
        found.append(("P2 DECODE-WRONG", {"symbolic": sym}))
    if pre is None or post is None or sym is None:
        tally.append("UNDECODED")
    if pre is None or pre != states[k]:
        return found, tally
    r = f.get("reachability")
    if not r and post is None:
        tally.append("TRIAGE-SKIPPED (post-state undecoded)")
    elif not r:
        tally.append("P3 TRIAGE-NO-VERDICT")
    elif r["kind"] == "unreachable":
        if r["depth"] >= k:
            found.append(("P2 TRIAGE-FALSE-UNREACHABLE", r))
        else:
            tally.append("P3 TRIAGE-TIMEOUT")
    elif r.get("steps") != k:
        found.append(("P2 TRIAGE-WRONG-DEPTH", {"steps": r.get("steps"), "want": k}))
    else:
        w = r.get("witness") or []
        got = [(x.get("action"), x.get("state")) for x in w]
        if got != want[:k + 1]:
            found.append(("P2 TRIAGE-WITNESS-WRONG", {"witness": got}))
    return found, tally


def one(a, seed):
    rng = random.Random(seed)
    k = rng.randint(0, a.max_phases)
    cmode = rng.choice(["none", "none", "state", "step"])
    path = os.path.join(a.work, f"case_{seed}.spock")
    state = rng.getstate()
    open(path, "w").write(spec(rng, k, "true", cmode))
    want, why = check_trace(a, path)
    if want is None or len(want) != k + 2:
        os.remove(path)
        return seed, f"{k}, {cmode} constraint", ["skipped"], [], None
    pinned = " &&\n        ".join(
        "(self.n != {} || ({}))".format(i, " && ".join(
            f"self.{n} == {lit(TYPES[n], s[n])}" for n, _, _ in FIELDS))
        for i, (_, s) in enumerate(want[:k + 1]))
    rng.setstate(state)
    src = spec(rng, k, pinned, cmode)
    open(path, "w").write(src)
    again, why = check_trace(a, path)
    if again != want:
        os.remove(path)
        return seed, f"{k}, {cmode} constraint", ["TOOL PINNED-SPEC-DIFFERS"], [], None
    f, why = prove_failure(a, path)
    if f is None:
        os.remove(path)
        return seed, f"{k}, {cmode} constraint", ["error"], [why], None
    found, tally = judge(k, want, f, sym_trace(a, path, k + 1))
    keep = None
    if found:
        keep = os.path.join(a.out, f"case_{seed}.spock")
        note = "".join(f"// check {i}: {act} {json.dumps(s)}\n" for i, (act, s) in enumerate(want))
        note += "".join(f"// {kind}: {json.dumps(d)}\n" for kind, d in found)
        open(keep, "w").write(note + src)
    os.remove(path)
    return seed, f"{k}, {cmode} constraint", tally or ([] if found else ["ok"]), found, keep


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    add_common_args(ap, "triage_fuzz")
    ap.add_argument("--seeds", default="0:100", help="FROM:TO (default 0:100)")
    ap.add_argument("--max-phases", type=int, default=3, help="most steps before `go` (default 3)")
    ap.add_argument("--timeout", type=int, default=300, help="seconds per spock run")
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    isolate_cache()
    a.out = out_dir("triage_fuzz", a.out)
    a.work = os.path.join(a.out, "work")
    os.makedirs(a.work, exist_ok=True)
    lo, hi = map(int, a.seeds.split(":"))
    tally, n_found = {}, 0
    with open(os.path.join(a.out, "results.jsonl"), "w") as res, cf.ThreadPoolExecutor(a.jobs) as ex:
        for seed, k, tags, found, keep in ex.map(lambda s: one(a, s), range(lo, hi)):
            for t in tags + [kind for kind, _ in found]:
                tally[t] = tally.get(t, 0) + 1
            for kind, detail in found:
                n_found += 1
                print(f"{kind}: seed {seed} (K = {k}): {json.dumps(detail)[:300]} ({keep})", flush=True)
                res.write(json.dumps({"seed": seed, "k": k, "finding": kind, "detail": detail,
                                      "spec": keep}) + "\n")
    print(json.dumps(tally))
    sys.exit(1 if n_found else 0)


if __name__ == "__main__":
    main()
