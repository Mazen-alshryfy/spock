#!/usr/bin/env python3
"""Question: on the same snapshot, how long does spock_gpu (Metal) take to check a model, against
spock_engine on every core, and do they agree? Which decision: when `--gpu` should be chosen and
where the GPU path loses.

A point is one model and one backend: one unmeasured warm-up run, then --repeats measured runs.
The backends take turns run by run (cpu, metal, cpu, metal, ...), so a change in the machine's
load touches both. A run is one gpucheck process (red-team driver, crates/spock_gpu/examples/
gpucheck.rs) timed with the wall clock around it: load and type check, then for cpu
spock_engine::check, for metal spock_engine::seed + lower + MSL compile + BFS (+ int widening
retries). gpucheck's own breakdown (ms, compile_ms, bfs_ms, ...) is kept with every run.
Correctness is part of the result: a run whose verdict, distinct, generated or depth differs
from the cpu runs is recorded as a mismatch and the point isn't comparable.

  gpu_bench.py --gpucheck BIN --cases cases.json --out results/RUN.json [--repeats 3] [--workers 12]
  (from the repo root: the cases' paths are relative to it)

cases.json: [{"file": "specs/x.spock", "model": "m", "flags": ["--safety-only"], "cpu": true}]
"""
import argparse, datetime, hashlib, json, os, platform, statistics, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import slot

SCHEMA = 1


def sh(cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=30).stdout.strip()
    except Exception as e:  # provenance is best effort
        return f"unavailable: {e}"


def provenance(args):
    snap = args.snapshot
    wip = os.path.join(snap, ".wip.diff")
    gpu_src = os.path.join(snap, "crates/spock_gpu/src")
    h = hashlib.sha256()
    for root, _, files in sorted(os.walk(gpu_src)):
        for f in sorted(files):
            with open(os.path.join(root, f), "rb") as fh:
                h.update(f.encode() + b"\0" + fh.read())
    return {
        "snapshot": snap,
        "snapshot_time": open(os.path.join(snap, ".snapshot_time")).read().strip() if os.path.exists(os.path.join(snap, ".snapshot_time")) else None,
        "base_commit": args.base_commit,
        "wip_diff_sha256": hashlib.sha256(open(wip, "rb").read()).hexdigest() if os.path.exists(wip) else None,
        "spock_gpu_src_sha256": h.hexdigest(),
        "gpucheck": os.path.abspath(args.gpucheck),
        "gpucheck_sha256": hashlib.sha256(open(args.gpucheck, "rb").read()).hexdigest(),
        "machine": {
            "model": sh(["sysctl", "-n", "hw.model"]),
            "cpu": sh(["sysctl", "-n", "machdep.cpu.brand_string"]),
            "ncpu": os.cpu_count(),
            "perf_cores": sh(["sysctl", "-n", "hw.perflevel0.physicalcpu"]),
            "eff_cores": sh(["sysctl", "-n", "hw.perflevel1.physicalcpu"]),
            "mem_bytes": sh(["sysctl", "-n", "hw.memsize"]),
            "os": platform.platform(),
        },
    }


def run_once(args, case, backend):
    inner = [args.gpucheck, case["file"], "--model", case["model"], "--backends", backend,
             "--workers", str(args.workers)] + case.get("flags", [])
    # Inside the shared GPU slot; with-timeout times the command itself, not the wait for the slot.
    cmd = slot.wrap(f"bench {case['model']} {backend}", args.deadline, inner)
    t0 = time.perf_counter()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True)
        waited = (time.perf_counter() - t0) * 1000.0
        wall = slot.wall_ms(p.stderr)
        load_start = slot.load_start(p.stderr)
        load = os.getloadavg()
        if p.returncode == 124:
            raise subprocess.TimeoutExpired(cmd, args.deadline)
        rows = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
        row = next((r for r in rows if r.get("backend") == backend), {})
        if p.returncode != 0 or "outcome" not in row:
            # A missing file, a load error, an ineligible model or a run error: no answer to time.
            sys.stderr.write(f"bench: no answer from {backend} on {case['file']}:{case['model']} (rc {p.returncode}): "
                             f"{(json.dumps(row) if row else p.stderr[-300:])[:300]}\n")
            wall = None
        return {"backend": backend, "wall_ms": round(wall, 1) if wall is not None else None,
                "slot_wait_and_run_ms": round(waited, 1), "load_start": load_start, "load_after": [round(x, 2) for x in load],
                "rc": p.returncode, "row": row, "stderr": p.stderr[-400:] if p.returncode else ""}
    except subprocess.TimeoutExpired:
        return {"backend": backend, "wall_ms": None, "load_after": [round(x, 2) for x in os.getloadavg()], "rc": "timeout", "row": {}}


def answer(row):
    return (row.get("outcome"), row.get("distinct"), row.get("generated"), row.get("depth"))


def summarize(point):
    out = {}
    for b in ("cpu", "metal"):
        runs = [r for r in point["runs"] if r["backend"] == b and r["wall_ms"] is not None]
        if not runs:
            continue
        walls = [r["wall_ms"] for r in runs]
        inner = [r["row"].get("ms") for r in runs if r["row"].get("ms") is not None]
        s = {"n": len(runs), "wall_ms_median": round(statistics.median(walls), 1),
             "wall_ms_min": min(walls), "wall_ms_max": max(walls)}
        if inner:
            s["inner_ms_median"] = round(statistics.median(inner), 1)
        if b == "metal":
            for k in ("compile_ms", "bfs_ms", "expand_ms", "claim_ms", "rehash_ms", "seed_ms"):
                vals = [r["row"].get(k) for r in runs if r["row"].get(k) is not None]
                if vals:
                    s[k + "_median"] = round(statistics.median(vals), 1)
            s["total_bits"] = runs[0]["row"].get("total_bits")
            s["tries"] = runs[0]["row"].get("tries")
        d = runs[0]["row"].get("distinct")
        if d and s.get("wall_ms_median"):
            s["distinct_per_s_wall"] = round(d / (s["wall_ms_median"] / 1000.0))
        out[b] = s
    answers = {answer(r["row"]) for r in point["runs"] if r["wall_ms"] is not None}
    failed = [r for r in point["runs"] if r["wall_ms"] is None]
    # Every run must answer, and all with the same verdict and counts.
    out["answers_agree"] = len(answers) == 1 and not failed
    out["failed_runs"] = len(failed)
    out["answer"] = list(next(iter(answers))) if len(answers) == 1 else [list(a) for a in answers]
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--gpucheck", required=True)
    ap.add_argument("--cases", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--repeats", type=int, default=3)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--deadline", type=int, default=900)
    ap.add_argument("--snapshot", default=".", help="the checkout gpucheck was built from (its .wip.diff and .snapshot_time, if any, are recorded)")
    ap.add_argument("--base-commit", default=None, help="default: git rev-parse --short HEAD in --snapshot")
    ap.add_argument("--cpu-repeats", type=int, default=None, help="fewer cpu runs for the large models")
    a = ap.parse_args()
    if a.base_commit is None:
        a.base_commit = sh(["git", "-C", a.snapshot, "rev-parse", "--short", "HEAD"])
    cases = json.load(open(a.cases))
    res = {"schemaVersion": SCHEMA, "generatedAt": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "provenance": provenance(a),
           "config": {"repeats": a.repeats, "cpu_repeats": a.cpu_repeats, "workers": a.workers,
                      "deadline_s": a.deadline, "cases": cases},
           "notes": "Each run holds the shared GPU slot (redteam/gpu/slot.py); wall clock (time.perf_counter, by with-timeout inside the slot) around each gpucheck process. cpu = spock_engine::check "
                    "with --workers; metal = spock_gpu raw Metal path (seed, lower, MSL compile, BFS, widening "
                    "retries), no CPU replay. One warm-up run per point, then repeats; backends alternate. "
                    "Machine shared with other sessions: see each run's load averages.",
           "points": []}
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    for case in cases:
        point = {"file": case["file"], "model": case["model"], "flags": case.get("flags", []), "runs": []}
        backends = ["cpu", "metal"] if case.get("cpu", True) else ["metal"]
        for b in backends:  # warm-up, unmeasured
            if b == "cpu" and case.get("cpu_warmup", True) is False:
                continue
            run_once(a, case, b)
        cpu_left = a.cpu_repeats if a.cpu_repeats is not None else a.repeats
        for i in range(a.repeats):
            for b in backends:
                if b == "cpu":
                    if cpu_left <= 0:
                        continue
                    cpu_left -= 1
                r = run_once(a, case, b)
                r["i"] = i
                point["runs"].append(r)
                print(f'{case["file"].split("/")[-1]}:{case["model"]} {b} #{i} wall={r["wall_ms"]}ms '
                      f'{r["row"].get("outcome")} d={r["row"].get("distinct")} load={(r.get("load_start") or r["load_after"])[0]}', flush=True)
        point["summary"] = summarize(point)
        res["points"].append(point)
        with open(a.out + ".tmp", "w") as fh:
            json.dump(res, fh, indent=1)
        os.replace(a.out + ".tmp", a.out)
    print("wrote", a.out)


if __name__ == "__main__":
    main()
