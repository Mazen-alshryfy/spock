#!/usr/bin/env python3
"""Round trip: every counterexample spock check prints, fed back to spock trace as JSONL,
must reproduce the same outcome (same kind and name); an ok model's traces aren't tested.

usage: trace_roundtrip.py [--jobs 2] [--spock BIN] [--out DIR] SPEC_OR_DIR..."""
import argparse, concurrent.futures as cf, json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, isolate_cache, out_dir, run_json
from differential import models_of, specs_in

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--max-distinct", default="300000")
    ap.add_argument("--timeout", type=int, default=300)
    add_common_args(ap, "trace_roundtrip")
    a = ap.parse_args()
    isolate_cache()
    out = out_dir("trace_roundtrip", a.out)
    jobs = [(s, m) for s in specs_in(a.paths) for m in models_of(s)]

    def one(job):
        spec, model = job
        d, code, err = run_json([a.spock, "check", spec, "--model", model, "--json", "--no-cache",
                                 "--max-distinct", a.max_distinct], a.timeout)
        if not d or not d.get("trace"):
            return None
        kind, name = d["outcome"]["kind"], d["outcome"].get("name")
        path = f"{out}/{os.path.basename(spec)[:-6]}_{model}.jsonl"
        with open(path, "w") as f:
            for st in d["trace"]:
                f.write(json.dumps({k: v for k, v in st.items() if k in ("action", "args", "state")}) + "\n")
        t, tcode, terr = run_json([a.spock, "trace", spec, path, "--model", model, "--json"], a.timeout)
        got = (t or {}).get("outcome", {})
        same = got.get("kind") == kind and got.get("name") == name if kind in ("invariant", "step_property") \
            else got.get("kind") not in (None, "error")
        if same:
            os.remove(path)
            return None
        return f"MISMATCH {spec} --model {model}: check {kind} {name}, trace {json.dumps(got)[:200]} ({path})"

    bad = 0
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for line in pool.map(one, jobs):
            if line:
                bad += 1
                print(line, flush=True)
    print(f"{bad} mismatch(es)")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
