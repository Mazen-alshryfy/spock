#!/usr/bin/env python3
"""Liveness: spock check --json must be identical (timings aside) whether a liveness check's
product keeps its nodes' successors, walks them again where it needs them, or lets them go
partway through its search (SPOCK_LIVE_KEPT_EDGES, RFD0006), down to the lasso. Only models
with temporal properties are run: the others build no product. A model that stops at
--max-distinct stops before liveness and is counted apart, since it compares nothing.

usage: live_edges_diff.py [--workers 1] [--jobs 2] [--spock BIN] [--out DIR] SPEC_OR_DIR.."""
import argparse, concurrent.futures as cf, json, os, re, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, isolate_cache, out_dir, run_json
from differential import model_body, models_of, specs_in
from workers_diff import strip

KNOB = "SPOCK_LIVE_KEPT_EDGES"
# Kept for good unless a product has over 2^27 successors; never; let go after a few, with the
# search's walks at their first steps; and after a few thousand, deep in it.
WAYS = {"kept": None, "walked": "0", "let_go_7": "7", "let_go_5000": "5000"}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--workers", default="1")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--max-distinct", default="2000000")
    ap.add_argument("--timeout", type=int, default=600)
    add_common_args(ap, "live_edges_diff")
    a = ap.parse_args()
    isolate_cache()
    out = out_dir("live_edges_diff", a.out)
    jobs = [(s, m) for s in specs_in(a.paths) for m in models_of(s)
            if re.search(r"\bproperties\s*=\s*\[\s*\S", model_body(s, m) or "")]

    def one(job):
        spec, model = job
        res, secs, stopped = {}, {}, False
        for name, kept in WAYS.items():
            env = {k: v for k, v in os.environ.items() if k != KNOB}
            if kept is not None:
                env[KNOB] = kept
            t = time.monotonic()
            d, code, err = run_json([a.spock, "check", spec, "--model", model, "--json", "--no-cache",
                                     "--workers", a.workers, "--max-distinct", a.max_distinct],
                                    a.timeout, env)
            secs[name] = time.monotonic() - t
            res[name] = json.dumps(strip(d), sort_keys=True) if d else f"no json (exit {code}) {err[-200:]}"
            stopped |= bool(d and d.get("unchecked"))
        return spec, model, res, secs, stopped

    diffs = unchecked = 0
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for spec, model, res, secs, stopped in pool.map(one, jobs):
            times = " ".join(f"{k} {v:.2f}s" for k, v in secs.items())
            unchecked += stopped
            if len(set(res.values())) > 1:
                diffs += 1
                base = f"{out}/{os.path.basename(spec)[:-6]}_{model}"
                for name, txt in res.items():
                    open(f"{base}.{name}.json", "w").write(txt + "\n")
                print(f"DIFF {spec} --model {model} ({times}; outputs in {base}.*.json)", flush=True)
            else:
                print(f"same {spec} --model {model} ({times}){' (stopped before liveness)' if stopped else ''}", flush=True)
    print(f"{diffs} difference(s) in {len(jobs)} models with temporal properties; "
          f"{unchecked} stopped before liveness")
    sys.exit(1 if diffs else 0)

if __name__ == "__main__":
    main()
