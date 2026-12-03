#!/usr/bin/env python3
"""spock_gpu at scale, against answers known in closed form: the synthetic models in models/
cover every Metal table (QUOT32, INLINE62, SLAB), growth, rehashes and the paged slab, with
exact distinct, generated and depth. Raw Metal rows (no CPU replay), each run in the GPU slot.

  scale.py --gpucheck BIN [--flagships]     (from the repo root)

--flagships adds LamportMutex N=4 (561,679,480 distinct per TLC, from warpspec's post; ~25 GB
and ~20 s on an M4 Pro) built from specs/lamport_mutex.spock + models/lamport_mutex_four.model.
Exits 1 on any wrong answer."""
import argparse, json, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import slot

CONV = ("ok", 33554432, 33554432, 256)
DBL = ("ok", 16777216, 50331649, 25)
CASES = [("conv52", "conv", CONV), ("conv62", "conv", CONV), ("conv70", "conv", CONV), ("conv100", "conv", CONV), ("conv512", "conv", CONV), ("conv540", "conv", CONV),
         ("dbl62", "q", DBL), ("dbl70", "q", DBL), ("dbl130", "q", DBL), ("chain20000", "m", ("ok", 40001, 79999, 20001))]


def run(gpucheck, path, model, deadline):
    p = subprocess.run(slot.wrap(f"scale {os.path.basename(path)}", deadline,
                                 [gpucheck, path, "--model", model, "--backends", "metal"]), capture_output=True, text=True)
    row = next((json.loads(l) for l in p.stdout.splitlines() if l.startswith("{") and '"metal"' in l), {})
    return p.returncode, row, slot.wall_ms(p.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--gpucheck", default=os.environ.get("GPUCHECK", "target/release/examples/gpucheck"))
    ap.add_argument("--flagships", action="store_true")
    ap.add_argument("--deadline", type=int, default=300)
    a = ap.parse_args()
    cases = [(os.path.join(HERE, "models", f + ".spock"), m, want) for f, m, want in CASES]
    tmp = None
    if a.flagships:
        tmp = tempfile.NamedTemporaryFile("w", suffix=".spock", delete=False)
        tmp.write(open("specs/lamport_mutex.spock").read() + "\n" + open(os.path.join(HERE, "models", "lamport_mutex_four.model")).read())
        tmp.close()
        cases.append((tmp.name, "four_procs", ("ok", 561679480, None, None)))
    bad = 0
    for path, model, want in cases:
        rc, row, wall = run(a.gpucheck, path, model, a.deadline)
        got = (row.get("outcome"), row.get("distinct"), row.get("generated"), row.get("depth"))
        ok = rc == 0 and all(w is None or w == g for w, g in zip(want, got))
        bad += not ok
        print(f"{'ok ' if ok else 'BAD'} {os.path.basename(path):24s} {model:10s} got {got} want {want} "
              f"bits={row.get('total_bits')} bfs_ms={row.get('bfs_ms')} rehashes={row.get('rehashes')} wall_ms={wall}"
              + ("" if rc == 0 else f" rc={rc} {row.get('run_error', '')[:120]}"), flush=True)
    if tmp:
        os.unlink(tmp.name)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
