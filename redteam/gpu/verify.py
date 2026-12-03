#!/usr/bin/env python3
"""Run gpucheck (cpu, packed, metal) on spec files and print whether the raw GPU verdicts and
counts match the engine's.

  GPUCHECK=path/to/gpucheck [EXTRA="--safety-only ..."] [BACKENDS=packed,metal] \
      python3 redteam/gpu/verify.py FILE.spock...

BACKENDS picks the rows compared with the engine's (default packed,metal; `metal` is the native
GPU on either platform, CUDA on Linux). Drop packed for models of tens of millions of states.

Each model prints `cpu=<outcome> d=<distinct> | packed=<..> metal=<..>`, where `=` is agreement:
- ok: the same distinct, generated and depth;
- a violation: the same kind, property and depth (a type invariant is matched by its field: the
  engine prints `invariant:State.f: 0..=3@N`, spock_gpu `invariant:f@N`);
- an engine `error:` matches a GPU `eval_error` or `int_overflow`.
`DIFF <outcome>` is a mismatch. `DIFF-NAME <outcome>` is the same kind and depth but another
property: a real bug when that property doesn't fail alone (P2-AH/P2-AN blame a field the GPU
wrongly thinks is out of type), but it can be legitimate when several properties fail at the
same depth, since the GPU may reach another violating state first; recheck it with the
property alone. A row that is ineligible, overflows 32 bits or stops at a seed is listed but
isn't a mismatch (spock_gpu falls back to the CPU), and so is `set_domain`: a runtime set element
outside its finite GPU domain (SetDomainExceeded, which check() turns into Ineligible), and
`loop_budget`: a loop with runtime bounds wider than the per-thread budget (fault 10, ae92daa). The last lines are `MISMATCHES N` and
`NAME_MISMATCHES N`; the exit status is 1 if either is non-zero."""
import json, os, subprocess, sys

VIOLATIONS = ("invariant", "property", "deadlock")


def kind(o):
    return o.split(":")[0].split("@")[0]


def claim(o):
    """(kind, name, depth) of a violation outcome; a type invariant keeps only its field."""
    head, _, depth = o.rpartition("@")
    name = head.partition(":")[2]
    if name.startswith("State.") and ": " in name:
        name = name[len("State."):].split(":")[0]
    return (kind(o), name, depth)


def compare(cpu, g):
    """'=' when the GPU row agrees with the engine's, 'name' for another property at the same
    kind and depth, else 'diff'."""
    co, go = cpu.get("outcome", ""), g["outcome"]
    if kind(co) == "error" and go in ("eval_error", "int_overflow"):
        return "="
    if kind(go) != kind(co):
        return "diff"
    if kind(co) == "ok":
        same = all(g.get(k) == cpu.get(k) for k in ("distinct", "generated", "depth"))
        return "=" if same else "diff"
    if kind(co) in VIOLATIONS:
        (ck, cn, cd), (gk, gn, gd) = claim(co), claim(go)
        if cd != gd:
            return "diff"
        return "=" if cn == gn else "name"
    return "="


def main():
    gpucheck = os.environ.get("GPUCHECK")
    if not gpucheck:
        sys.exit("set GPUCHECK to a gpucheck binary (see redteam/gpu/README.md)")
    extra = os.environ.get("EXTRA", "").split()
    backends = [b for b in os.environ.get("BACKENDS", "packed,metal").split(",") if b]
    bad = names = 0
    for path in sys.argv[1:]:
        src = open(path).read()
        models = [l.split()[1] for l in src.splitlines() if l.startswith("model ")]
        for m in models:
            p = subprocess.run([gpucheck, path, "--model", m, "--backends", ",".join(["cpu"] + backends)] + extra,
                               capture_output=True, text=True, timeout=900)
            rows = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
            by = {r.get("backend"): r for r in rows}
            cpu = by.get("cpu")
            if cpu is None:
                print(f"{path}:{m} LOAD {rows[:1]} {p.stderr[-200:]}")
                continue
            out = []
            for b in backends:
                g = by.get(b, {})
                if "outcome" not in g:
                    tag = ("ineligible" if "ineligible" in g else "run_error" if "run_error" in g
                           else "seed_done" if "seed_done" in g else "?")
                    out.append(f"{b}={tag}" + (f"({g.get('run_error', '')[:80]})" if tag == "run_error" else ""))
                    bad += tag == "run_error"
                    continue
                if g["outcome"] in ("overflow_32", "set_domain", "loop_budget"):
                    out.append(f"{b}={g['outcome']}")
                    continue
                verdict = compare(cpu, g)
                if verdict == "=":
                    out.append(f"{b}==")
                elif verdict == "name":
                    out.append(f"{b}=DIFF-NAME {g['outcome']}")
                    names += 1
                else:
                    out.append(f"{b}=DIFF {g['outcome']}")
                    bad += 1
            print(f"{path.split('/')[-1]}:{m} cpu={cpu.get('outcome', '')[:50]} d={cpu.get('distinct')} | " + " ".join(out))
    print("MISMATCHES", bad)
    print("NAME_MISMATCHES", names)
    sys.exit(1 if bad or names else 0)


if __name__ == "__main__":
    main()
