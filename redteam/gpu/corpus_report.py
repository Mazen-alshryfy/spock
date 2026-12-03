#!/usr/bin/env python3
"""Summarize corpus.py's results.jsonl: raw cpu vs packed vs metal, strictly. A violation must
match in kind, property and depth (a type invariant by its field: the engine prints
`invariant:State.f: 0..=3@N`, spock_gpu `invariant:f@N`); ok must match in distinct, generated
and depth; an engine evaluation error matches a GPU eval_error or int_overflow. Then the eligible
models with timings, the rest, and the ineligibility reasons.

  corpus_report.py OUT/results.jsonl"""
import collections, json, sys


def claim(o):
    kind = o.split(":")[0].split("@")[0]
    if kind not in ("invariant", "property", "deadlock") or "@" not in o:
        return None
    head, _, depth = o.rpartition("@")
    name = head.partition(":")[2]
    if name.startswith("State.") and ": " in name:
        name = name[len("State."):].split(":")[0]
    return (kind, name, depth)


def agree(cpu, x):
    co, xo = cpu.get("outcome", ""), x.get("outcome", "")
    if co.startswith("error"):
        return xo in ("eval_error", "int_overflow") or xo.startswith("error")
    if co == "ok" or xo == "ok":
        return co == xo and all(cpu.get(k) == x.get(k) for k in ("distinct", "generated", "depth"))
    return claim(co) is not None and claim(co) == claim(xo)


rows = [json.loads(l) for l in open(sys.argv[1])]
elig, mism, inel, other = [], [], collections.Counter(), []
for r in rows:
    by = {x.get("backend"): x for x in r["rows"]}
    cpu = by.get("cpu", {})
    if r["rc"] != 0:
        other.append((r["file"], r["model"], r["rc"], (r.get("stderr") or "")[-120:]))
        continue
    g = by.get("metal", {})
    if "ineligible" in g:
        inel[g["ineligible"][:80]] += 1
        continue
    if "seed_done" in g or "outcome" not in g:
        other.append((r["file"], r["model"], "no-gpu-outcome", json.dumps(g)[:160]))
        continue
    if g.get("outcome") in ("overflow_32", "set_domain", "loop_budget"):
        # spock_gpu::check falls back to the CPU (Ineligible) for each.
        inel["fallback: " + g["outcome"]] += 1
        continue
    for b in ("packed", "metal"):
        x = by.get(b, {})
        if not agree(cpu, x):
            mism.append((r["file"], r["model"], b, cpu.get("outcome"), cpu.get("distinct"), cpu.get("generated"),
                         cpu.get("depth"), x.get("outcome"), x.get("distinct"), x.get("generated"), x.get("depth")))
    elig.append((r["file"], r["model"], cpu.get("outcome", "")[:34], cpu.get("distinct"), cpu.get("ms"),
                 g.get("ms"), g.get("compile_ms"), g.get("bfs_ms"), g.get("total_bits"), g.get("actions")))
print(f"{len(rows)} models: {len(elig)} eligible, {sum(inel.values())} ineligible, {len(other)} other")
print(f"MISMATCHES {len(mism)}")
for m in mism:
    print("  MISMATCH", m)
print("eligible (by distinct): file model cpu-outcome distinct cpu_ms metal_ms compile_ms bfs_ms bits actions")
for e in sorted(elig, key=lambda e: -(e[3] or 0)):
    print("  ", e)
faster = [e for e in elig if e[4] is not None and e[5] is not None and e[5] < e[4]]
print(f"metal faster end to end (same run, cpu at the run's --workers): {len(faster)} of {len(elig)}")
print("other:")
for o in other:
    print("  ", o)
print("ineligible reasons:")
for k, n in inel.most_common():
    print(f"  {n:3d} {k}")
sys.exit(1 if mism else 0)
