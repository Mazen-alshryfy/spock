#!/usr/bin/env python3
"""Trace validation before and after a change: spock trace --json must be identical (timings
aside) on two builds (RFD0008). Each model gets traces made from the counterexample spock check
prints, if it has one: as it is, without its actions, without its states, and with its lines
reversed. Every model also gets one, two and three open lines, which observe nothing.

usage: trace_diff.py --baseline OLD [--jobs 2] [--spock NEW] [--out DIR] SPEC_OR_DIR.."""
import argparse, concurrent.futures as cf, json, os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, existing_binary, isolate_cache, out_dir, run_json
from differential import models_of, specs_in
from workers_diff import strip

def traces(steps):
    """The traces to check, by name, as JSON lines."""
    out = {f"open{n}": '{"state": {}}\n' * n for n in (1, 2, 3)}
    if steps:
        lines = lambda keys, order: "".join(
            json.dumps({k: v for k, v in s.items() if k in keys}) + "\n" for s in order)
        out["trace"] = lines(("action", "args", "state"), steps)
        out["states"] = lines(("state",), steps)
        out["actions"] = lines(("action", "args"), steps)
        out["reversed"] = lines(("action", "args", "state"), steps[::-1])
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--baseline", required=True, type=existing_binary, help="the spock to compare with")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--max-distinct", default="100000")
    ap.add_argument("--max-states", default="100000")
    ap.add_argument("--timeout", type=int, default=300)
    add_common_args(ap, "trace_diff")
    a = ap.parse_args()
    isolate_cache()
    out = out_dir("trace_diff", a.out)
    builds = {"baseline": a.baseline, "spock": a.spock}
    jobs = [(s, m) for s in specs_in(a.paths) for m in models_of(s)]

    def one(job):
        spec, model = job
        d, code, err = run_json([a.baseline, "check", spec, "--model", model, "--json", "--no-cache",
                                 "--max-distinct", a.max_distinct], a.timeout)
        found, secs = [], {name: 0.0 for name in builds}
        made = traces((d or {}).get("trace"))
        for kind, text in made.items():
            path = f"{out}/{os.path.basename(spec)[:-6]}_{model}.{kind}.jsonl"
            open(path, "w").write(text)
            res = {}
            for name, spock in builds.items():
                t = time.monotonic()
                r, code, err = run_json([spock, "trace", spec, path, "--model", model, "--json",
                                         "--max-states", a.max_states], a.timeout)
                secs[name] += time.monotonic() - t
                res[name] = json.dumps(strip(r), sort_keys=True) if r else f"no json (exit {code}) {err[-200:]}"
            if len(set(res.values())) > 1:
                for name, txt in res.items():
                    open(f"{path}.{name}.json", "w").write(txt + "\n")
                found.append(kind)
            else:
                os.remove(path)
        return spec, model, found, secs, len(made)

    diffs, checked, total = 0, 0, {name: 0.0 for name in builds}
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for spec, model, found, secs, made in pool.map(one, jobs):
            checked += made
            times = " ".join(f"{k} {v:.2f}s" for k, v in secs.items())
            for k, v in secs.items():
                total[k] += v
            if found:
                diffs += len(found)
                print(f"DIFF {spec} --model {model}: {', '.join(found)} ({times}; in {out})", flush=True)
            else:
                print(f"same {spec} --model {model} ({times})", flush=True)
    times = ", ".join(f"{k} {v:.1f}s" for k, v in total.items())
    print(f"{diffs} difference(s) in {checked} traces of {len(jobs)} models (trace time: {times})")
    sys.exit(1 if diffs else 0)

if __name__ == "__main__":
    main()
