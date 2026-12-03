#!/usr/bin/env python3
"""Backends: spock check --json must be identical (timings aside) on machine code and on Pulley
bytecode (SPOCK_PULLEY=1, RFD0011), including the first problem found and its trace. The
binary must be built with both: `cargo gc build --release -p spock-cli --features
spock_engine/pulley`.

usage: backend_diff.py [--workers 1] [--jobs 2] [--spock BIN] [--out DIR] SPEC_OR_DIR.."""
import argparse, concurrent.futures as cf, json, os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, isolate_cache, out_dir, run_json
from differential import models_of, specs_in
from workers_diff import strip

BACKENDS = {"jit": {}, "pulley": {"SPOCK_PULLEY": "1"}}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--workers", default="1")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--max-distinct", default="600000")
    ap.add_argument("--timeout", type=int, default=300)
    add_common_args(ap, "backend_diff")
    a = ap.parse_args()
    isolate_cache()
    out = out_dir("backend_diff", a.out)
    jobs = [(s, m) for s in specs_in(a.paths) for m in models_of(s)]

    def one(job):
        spec, model = job
        res, secs = {}, {}
        for name, extra in BACKENDS.items():
            env = {k: v for k, v in os.environ.items() if k != "SPOCK_PULLEY"}
            env.update(extra)
            t = time.monotonic()
            d, code, err = run_json([a.spock, "check", spec, "--model", model, "--json", "--no-cache",
                                     "--workers", a.workers, "--max-distinct", a.max_distinct],
                                    a.timeout, env)
            secs[name] = time.monotonic() - t
            res[name] = json.dumps(strip(d), sort_keys=True) if d else f"no json (exit {code}) {err[-200:]}"
        return spec, model, res, secs

    diffs = 0
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for spec, model, res, secs in pool.map(one, jobs):
            times = " ".join(f"{k} {v:.2f}s" for k, v in secs.items())
            if len(set(res.values())) > 1:
                diffs += 1
                base = f"{out}/{os.path.basename(spec)[:-6]}_{model}"
                for name, txt in res.items():
                    open(f"{base}.{name}.json", "w").write(txt + "\n")
                print(f"DIFF {spec} --model {model} ({times}; outputs in {base}.*.json)", flush=True)
            else:
                print(f"same {spec} --model {model} ({times})", flush=True)
    print(f"{diffs} difference(s) in {len(jobs)} models")
    sys.exit(1 if diffs else 0)

if __name__ == "__main__":
    main()
