#!/usr/bin/env python3
"""spock's wasm module must answer as the native build does (RFD0011). On every model,
`check --json` is compared with the module's `check` under node, and `trace --json` with its
`trace`, on engine/trace_diff.py's traces: made from the model's counterexample, and open ones.
Timings aside, the reports must be identical. A spec that uses another file can't be checked
in wasm, which reads no files, and is counted apart. Each model's line gives both times and the
module's memory after the check, which a Worker's 128 MB must hold. A module that throws
instead of answering, as when a check needs more than wasm32's 4 GiB, is counted apart too,
with what it threw and the memory it had then.

Build the module first, with crates/spock_wasm/build.sh.
usage: parity.py [--pkg DIR] [--jobs 2] [--spock BIN] [--out DIR] SPEC_OR_DIR.."""
import argparse, concurrent.futures as cf, json, os, statistics, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, os.path.join(HERE, "..", "engine"))
from common import add_common_args, isolate_cache, out_dir, repo_root, run
from differential import models_of, specs_in
from trace_diff import traces
from workers_diff import strip

# What the module says when a spec's `use` makes it read a file.
NO_FILES = "operation not supported on this platform"
MIB = 1 << 20

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--pkg", default=os.path.join(repo_root(), "crates", "spock_wasm", "pkg"),
                    help="build.sh's package (default: crates/spock_wasm/pkg)")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--max-distinct", default="600000")
    ap.add_argument("--timeout", type=int, default=600)
    add_common_args(ap, "wasm_parity")
    a = ap.parse_args()
    if not os.path.exists(os.path.join(a.pkg, "spock.js")):
        sys.exit(f"no {a.pkg}/spock.js: build it with crates/spock_wasm/build.sh")
    isolate_cache()
    out = out_dir("wasm_parity", a.out)
    node = [os.environ.get("NODE", "node"), os.path.join(HERE, "run.mjs")]
    jobs = [(s, m) for s in specs_in(a.paths) for m in models_of(s)]
    # The first runs of a binary macOS hasn't seen take half a second more: not the check's.
    run([a.spock, "--version"], 60)

    def native(args):
        t = time.monotonic()
        code, o, e = run([a.spock, *args, "--json"], a.timeout)
        secs = time.monotonic() - t
        try:
            return json.loads(o), secs
        except ValueError:
            return f"no json (exit {code}) {e[-200:]}", secs

    def wasm(args):
        code, o, e = run(node + args, a.timeout)
        try:
            meta = json.loads(e.strip().splitlines()[-1])
        except (ValueError, IndexError):
            meta = {}
        try:
            return json.loads(o), meta
        except ValueError:
            return f"no json (exit {code}) {e[-300:]}", meta

    def text(d):
        return json.dumps(strip(d), sort_keys=True) if isinstance(d, dict) else d

    def keep(path, n, w):
        for name, d in (("native", n), ("wasm", w)):
            open(f"{path}.{name}.json", "w").write(text(d) + "\n")

    def one(job):
        spec, model = job
        name = f"{out}/{os.path.basename(spec)[:-6]}_{model}"
        n, secs = native(["check", spec, "--model", model, "--no-cache", "--workers", "1",
                          "--max-distinct", a.max_distinct])
        w, meta = wasm(["check", a.pkg, spec, model, a.max_distinct])
        row = {"spec": spec, "model": model, "native_s": round(secs, 3),
               "wasm_s": round(meta.get("ms", 0) / 1000, 3), "memory": meta.get("memory"),
               "distinct": n.get("distinct") if isinstance(n, dict) else None}
        outcome = w.get("outcome", {}) if isinstance(w, dict) else {}
        if outcome.get("kind") == "error" and NO_FILES in outcome.get("message", ""):
            return {**row, "check": "use", "traces": 0, "trace_diffs": []}
        if isinstance(w, dict) and "thrown" in w:
            keep(f"{name}.check", n, w)
            return {**row, "check": "THREW", "thrown": w["thrown"], "traces": 0, "trace_diffs": []}
        row["check"] = "same" if text(n) == text(w) else "DIFF"
        if row["check"] == "DIFF":
            keep(f"{name}.check", n, w)
        made = traces(n.get("trace") if isinstance(n, dict) else None)
        diffs = []
        for kind, lines in made.items():
            path = f"{name}.{kind}.jsonl"
            open(path, "w").write(lines)
            tn, _ = native(["trace", spec, path, "--model", model])
            tw, _ = wasm(["trace", a.pkg, spec, model, path])
            if text(tn) == text(tw):
                os.remove(path)
            else:
                keep(path, tn, tw)
                diffs.append(kind)
        return {**row, "traces": len(made), "trace_diffs": diffs}

    rows = []
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for r in pool.map(one, jobs):
            rows.append(r)
            mem = f"{r['memory'] / MIB:.1f} MiB" if r["memory"] else "?"
            line = f"{r['check']} {r['spec']} --model {r['model']}: native {r['native_s']:.2f}s, wasm {r['wasm_s']:.2f}s, {mem}"
            if r["check"] == "THREW":
                line += f": {r['thrown'][:100]}"
            elif r["check"] != "use":
                bad = r["trace_diffs"]
                line += f"; {r['traces']} traces, " + (f"DIFF {', '.join(bad)}" if bad else "same")
            print(line, flush=True)
    json.dump(rows, open(f"{out}/parity.json", "w"), indent=1)
    checked = [r for r in rows if r["check"] in ("same", "DIFF")]
    differ = [r for r in checked if r["check"] == "DIFF"]
    threw = [r for r in rows if r["check"] == "THREW"]
    used = len(rows) - len(checked) - len(threw)
    traced = sum(r["traces"] for r in checked)
    trace_diffs = sum(len(r["trace_diffs"]) for r in checked)
    big = sorted((r for r in checked if (r["memory"] or 0) > 128 * MIB), key=lambda r: -r["memory"])
    slow = [r["wasm_s"] / r["native_s"] for r in checked if r["native_s"] >= 0.5 and r["wasm_s"]]
    print(f"{len(rows)} models: {len(checked) - len(differ)} the same, {len(differ)} different, "
          f"{len(threw)} thrown, {used} using another file; {traced} traces: "
          f"{traced - trace_diffs} the same, {trace_diffs} different (in {out})")
    for r in threw:
        print(f"thrown: {r['spec']} --model {r['model']}, at {r['memory'] / MIB:.0f} MiB: {r['thrown'][:120]}")
    if big:
        print(f"{len(big)} past 128 MiB in wasm: " +
              ", ".join(f"{os.path.basename(r['spec'])[:-6]} {r['model']} {r['memory'] / MIB:.0f}" for r in big))
    if slow:
        print(f"wasm / native time on the {len(slow)} models native takes 0.5 s or more for: "
              f"median {statistics.median(slow):.2f}, {min(slow):.2f} to {max(slow):.2f}")
    sys.exit(1 if differ or threw or trace_diffs else 0)

if __name__ == "__main__":
    main()
