#!/usr/bin/env python3
"""gpu_fuzz.py over a seed range in chunks, each chunk one hold of the shared GPU slot
(slot.py), so other sessions get the GPU between chunks. Resumable (a chunk with a `done` file
is skipped); each chunk's tally is appended to OUT/chunks.log.

  fuzz_chunks.py LO HI STEP OUT [gpu_fuzz.py args, e.g. --gpucheck BIN --avoid ctor_guard]"""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import slot

lo, hi, step, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
extra = sys.argv[5:]
fuzz = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gpu_fuzz.py")
deadline = int(os.environ.get("CHUNK_DEADLINE", "900"))
os.makedirs(out, exist_ok=True)
for a in range(lo, hi, step):
    b = min(a + step, hi)
    d = os.path.join(out, f"c{a}")
    if os.path.exists(os.path.join(d, "done")):
        continue
    cmd = ["python3", fuzz, "--seeds", f"{a}:{b}", "--jobs", "2", "--out", d] + extra
    p = subprocess.run(slot.wrap(f"gpu_fuzz {a}:{b}", deadline, cmd), stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    with open(os.path.join(out, "chunks.log"), "a") as log:
        log.write(f"chunk {a}:{b} rc={p.returncode}\n{p.stdout[-1500:]}\n")
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "done"), "w").write(str(p.returncode))
print("all chunks done")
