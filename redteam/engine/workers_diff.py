#!/usr/bin/env python3
"""Determinism: spock check --json must be identical (timings aside) at 1, 3 and 8 workers,
including the first problem found and its trace.

usage: workers_diff.py [--workers 1,3,8] [--jobs 2] [--spock BIN] [--out DIR] SPEC_OR_DIR..."""
import argparse, concurrent.futures as cf, json, os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, isolate_cache, out_dir, run_json
from differential import models_of, specs_in

TIMING = {"elapsed", "seconds", "time", "elapsed_ms", "duration"}

def strip(o):
    if isinstance(o, dict):
        return {k: strip(v) for k, v in o.items() if k not in TIMING}
    if isinstance(o, list):
        return [strip(x) for x in o]
    return o

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--workers", default="1,3,8")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--max-distinct", default="600000")
    ap.add_argument("--timeout", type=int, default=300)
    add_common_args(ap, "workers_diff")
    a = ap.parse_args()
    isolate_cache()
    out = out_dir("workers_diff", a.out)
    ws = a.workers.split(",")
    jobs = [(s, m) for s in specs_in(a.paths) for m in models_of(s)]

    def one(job):
        spec, model = job
        res = {}
        for w in ws:
            d, code, err = run_json([a.spock, "check", spec, "--model", model, "--json", "--no-cache",
                                     "--workers", w, "--max-distinct", a.max_distinct], a.timeout)
            res[w] = json.dumps(strip(d), sort_keys=True) if d else f"no json (exit {code}) {err[-200:]}"
        return spec, model, res

    diffs = 0
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for spec, model, res in pool.map(one, jobs):
            if len(set(res.values())) > 1:
                diffs += 1
                base = f"{out}/{os.path.basename(spec)[:-6]}_{model}"
                for w, txt in res.items():
                    open(f"{base}.w{w}.json", "w").write(txt + "\n")
                print(f"DIFF {spec} --model {model} (outputs in {base}.w*.json)", flush=True)
    print(f"{diffs} difference(s) in {len(jobs)} models")
    sys.exit(1 if diffs else 0)

if __name__ == "__main__":
    main()
