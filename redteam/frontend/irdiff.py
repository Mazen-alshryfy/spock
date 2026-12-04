#!/usr/bin/env python3
"""irdiff.py OLD NEW DIR...: `check --no-cache --ir` (each model, where a file has several) on every
.spock under DIRs, by two spock CLIs; prints each file whose IR or diagnostic differs, and where.
A front-end change that should change no program shows as no line; one that renumbers or drops
dead locals shows as a few, to read (ae6e8a9: 5 of 767 files, consts renumbered, a dead local)."""
import os, re, subprocess, sys, hashlib
old, new, dirs = sys.argv[1], sys.argv[2], sys.argv[3:]
files = sorted(os.path.join(r, f) for d in dirs for r, _, fs in os.walk(d) for f in fs if f.endswith(".spock"))
def ir(b, f, m):
    cmd = [b, "check", f, "--no-cache", "--ir"] + (["--model", m] if m else [])
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=120, cwd=os.path.dirname(f))
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", ""
diff = n = 0
for f in files:
    src = open(f, errors="replace").read()
    ms = re.findall(r"^model\s+(\w+)", src, re.M)
    for m in (ms if len(ms) > 1 else [None]):
        n += 1
        a, b = ir(old, f, m), ir(new, f, m)
        if a != b:
            diff += 1
            al, bl = a[1].splitlines(), b[1].splitlines()
            k = next((i for i in range(min(len(al), len(bl))) if al[i] != bl[i]), min(len(al), len(bl)))
            print(f"DIFF {f} rc {a[0]}/{b[0]} lines {len(al)}/{len(bl)} first@{k}: {al[k].strip()[:60] if k < len(al) else '-'} | {bl[k].strip()[:60] if k < len(bl) else '-'}", flush=True)
print(f"IRDIFF {n} programs, {diff} differ")
