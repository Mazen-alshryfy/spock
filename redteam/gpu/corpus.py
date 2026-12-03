#!/usr/bin/env python3
"""Every model of a specs dir through gpucheck on cpu, packed and metal: RAW verdicts and counts,
one model at a time inside the shared GPU slot (slot.py), resumable.

  GPUCHECK=BIN [TIMEOUT=240] [WORKERS=4] [EXTRA="--safety-only"] corpus.py SPECS OUT

Appends one JSON row per model to OUT/results.jsonl ({file, model, rows, rc, stderr, s}); a rerun
skips the models already there. rc is "timeout" when with-timeout killed the run. Then
corpus_report.py OUT/results.jsonl."""
import json, os, re, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import slot

G = os.environ.get("GPUCHECK", "target/release/examples/gpucheck")
specs, out = sys.argv[1], sys.argv[2]
timeout = int(os.environ.get("TIMEOUT", "240"))
extra = os.environ.get("EXTRA", "").split()
os.makedirs(out, exist_ok=True)
G = os.path.abspath(G)
cases = []
for f in sorted(os.listdir(specs)):
    if f.endswith(".spock"):
        for m in re.findall(r"^model (\w+)", open(os.path.join(specs, f)).read(), re.M):
            cases.append((f, m))
rp = os.path.join(out, "results.jsonl")
done = set()
if os.path.exists(rp):
    for l in open(rp):
        d = json.loads(l)
        done.add((d["file"], d["model"]))
todo = [c for c in cases if c not in done]
with open(rp, "a") as fh:
    for f, m in todo:
        t0 = time.time()
        cmd = [G, f, "--model", m, "--backends", "cpu,packed,metal", "--workers", os.environ.get("WORKERS", "4")] + extra
        r = subprocess.run(slot.wrap(f"corpus {f}:{m}", timeout, cmd), cwd=specs, capture_output=True, text=True)
        rows = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
        rc = "timeout" if r.returncode == 124 else r.returncode
        fh.write(json.dumps({"file": f, "model": m, "rows": rows, "rc": rc,
                             "stderr": r.stderr[-600:] if r.returncode else "",
                             "s": round(time.time() - t0, 1)}) + "\n")
        fh.flush()
print("done", len(todo), "of", len(cases))
