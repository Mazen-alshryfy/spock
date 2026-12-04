#!/usr/bin/env python3
"""The strict GPU regression: every repro and probe through verify.py (the engine's answer against
the raw packed and GPU rows), one group at a time inside the GPU slot (slot.py).

  GPUCHECK=BIN python3 redteam/gpu/regress.py [--groups a,b] [--big] [--workers 4]
                                              [--deadline 290] [--log FILE]

A mismatch on the KNOWN list below is reported as known, with its reason; anything else is NEW,
and makes the exit status 1. So are a group that times out and a model that doesn't load. The
GPU rows are Metal on macOS and CUDA on Linux (gpucheck labels both `metal`).

Groups, under redteam/:
  repros      repros/gpu, repros/engine (but P0-X's 34.6M-state repro, which is in `big`;
              P2-AQ's, which takes minutes on either GPU; and P1-V's and its residual's,
              which exhaust memory: run those by hand, with capped_diff.py; and P1-W's, which keeps
              one GPU thread busy for minutes: never on Metal). P2-AV's and P1-AC's repros
              are in since 2871dff fixed them: before it, each P2-AV model waits out Metal's 20 s
              compile deadline, and P1-AC's takes 430 MB to lower)
  probes      gpu/probes/*.spock and the conv52 scale model
  batch_init  gpu/probes/deep_batch, gpu/probes/init_pack
  burst       gpu/probes/burst: levels far past the GPU's growth estimate, on every table
  <dir>       each directory of gpu/regress: the probe sets that found P0-P ... P0-V and
              P2-AD ... P2-AN, as the audits ran them, slab_flat (08618aa's flat SLAB:
              novelty swings, a shared successor, deadlock, candidate chunking), and
              dropped_errors (P2-AU: the failing parts a binder, a literal's consumer or an
              enabled() drops, and the untaken branches that must not fail)
  big         (--big only) gpu/probes/burst/big and P0-X's repro: 1M to 35M states (bursts,
              the flat-to-partitioned SLAB handoff, shared successors, a cascade after a deep
              chain), the GPU row only, ~5 GB of CPU memory for the engine's side. It runs one
              file per slot job, each with its own --deadline: as one job it took 263 s of 290
              on CUDA at 333dfcc and timed out at ae92daa, losing every row

WARNING: on Metal, run --big only with spock_gpu at 39cc560 or later. Before it, P0-X's model
hangs the GPU, and macOS's watchdog reboots the machine about 40 s later; a hung Metal
dispatch can't be stopped from the host.
"""
import argparse, fnmatch, glob, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
RT = os.path.dirname(HERE)  # redteam/
sys.path.insert(0, HERE)
import slot

PLATFORM = "darwin" if sys.platform == "darwin" else "linux"

# (file pattern, model pattern, platform or "*", text in the GPU column, reason)
KNOWN = [
    ("set_elems.spock", "e_any_order_err", "*", "DIFF",
     "not a bug: depth 2 holds both a violation and a division by zero; the engine reports the "
     "first in TLC's order, the GPU whichever its threads meet; check() replays"),
    ("e_any_order_err.spock", "*", "*", "DIFF", "not a bug: as set_elems.spock e_any_order_err"),
    ("i_20k_two_viol.spock", "*", "*", "DIFF-NAME",
     "not a bug: two invariants fail at depth 2 in different states; the GPU may meet either first"),
]


def groups(big):
    gs = [
        ("repros", ["repros/gpu/*.spock", "repros/engine/*.spock"],
         ["repros/gpu/p0x_*", "repros/gpu/p2aq_*", "repros/gpu/p1v_*", "repros/gpu/p1w_*"], None, False),
        ("probes", ["gpu/probes/*.spock", "gpu/models/conv52.spock"], [], None, False),
        ("batch_init", ["gpu/probes/deep_batch/*.spock", "gpu/probes/init_pack/*.spock"], [], None, False),
        ("burst", ["gpu/probes/burst/*.spock"], [], None, False),
    ]
    for d in sorted(os.listdir(os.path.join(HERE, "regress"))):
        if os.path.isdir(os.path.join(HERE, "regress", d)):
            gs.append((d, [f"gpu/regress/{d}/*.spock"], [], None, False))
    if big:
        gs.append(("big", ["gpu/probes/burst/big/*.spock", "repros/gpu/p0x_*.spock"], [], "metal", True))
    return gs


def files(pats, excl):
    out = []
    for p in pats:
        for f in sorted(glob.glob(os.path.join(RT, p))):
            rel = os.path.relpath(f, RT)
            if not any(fnmatch.fnmatch(rel, e) for e in excl):
                out.append(f)
    return out


def known(line):
    """The reason, if every deviating GPU column of a verify.py line is on the KNOWN list."""
    head, _, cols = line.partition(" | ")
    fm, _, _ = head.partition(" cpu=")
    f, _, m = fm.rpartition(":")
    bad = [c for c in re.split(r" (?=\w+=)", cols) if "DIFF" in c or "run_error" in c]
    reasons = []
    for c in bad:
        r = next((why for fp, mp, plat, text, why in KNOWN
                  if fnmatch.fnmatch(f, fp) and fnmatch.fnmatch(m, mp) and plat in ("*", PLATFORM)
                  and text in c and not (text == "DIFF" and "DIFF-NAME" in c)), None)
        if r is None:
            return None
        reasons.append(r)
    return reasons[0] if reasons else None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--gpucheck", default=os.environ.get("GPUCHECK"))
    ap.add_argument("--groups", default=None, help="comma-separated group names (default: all)")
    ap.add_argument("--big", action="store_true", help="add the `big` group (see the warning above)")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--deadline", type=int, default=290, help="seconds per group, inside the slot")
    ap.add_argument("--log", default=None, help="also append verify.py's full output here")
    a = ap.parse_args()
    if not a.gpucheck:
        sys.exit("set GPUCHECK or --gpucheck to a gpucheck binary (see redteam/gpu/README.md)")
    want = set(a.groups.split(",")) if a.groups else None
    log = open(a.log, "a") if a.log else None
    new = 0
    for name, pats, excl, backends, per_file in groups(a.big or bool(want and "big" in want)):
        if want and name not in want:
            continue
        fs = files(pats, excl)
        if not fs:
            continue
        env = dict(os.environ, GPUCHECK=os.path.abspath(a.gpucheck), EXTRA=f"--workers {a.workers}")
        if backends:
            env["BACKENDS"] = backends
        kn, nw, lines, mism, names, wall = [], [], [], 0, 0, 0.0
        for chunk in ([[f] for f in fs] if per_file else [fs]):
            label = f"regress {name}" + (f" {os.path.basename(chunk[0])}" if per_file else "")
            # -u: the rows a timed-out job finished still reach us.
            cmd = slot.wrap(label, a.deadline, [sys.executable, "-u", os.path.join(HERE, "verify.py")] + chunk)
            p = subprocess.run(cmd, capture_output=True, text=True, env=env)
            out = p.stdout
            if log:
                log.write(f"=== {label}\n{out}{p.stderr}rc={p.returncode}\n")
                log.flush()
            ls = out.splitlines()
            lines += ls
            m = next((l.split()[1] for l in ls if l.startswith("MISMATCHES ")), None)
            n = next((l.split()[1] for l in ls if l.startswith("NAME_MISMATCHES ")), None)
            wall += float(slot.wall_ms(p.stderr) or 0)
            if p.returncode == 124 or m is None:
                nw.append(f"{label} gave no summary (rc={p.returncode}): timed out or crashed; "
                          f"stderr: {p.stderr.strip()[-200:]}")
            else:
                mism, names = mism + int(m), names + int(n or 0)
        models = sum(1 for l in lines if " cpu=" in l or " LOAD " in l)
        for l in lines:
            if " LOAD " in l:
                nw.append(l)
            elif " | " in l and ("DIFF" in l or "run_error" in l):
                r = known(l)
                (kn if r else nw).append((l, r) if r else l)
        new += len(nw)
        print(f"{name:16s} models={models:4d} mismatches={mism} name_mismatches={names} "
              f"known={len(kn)} NEW={len(nw)} wall_ms={round(wall, 1)}", flush=True)
        for l, r in kn:
            print(f"    known: {l.split(' | ')[0][:70]}  ({r[:90]})")
        for l in nw:
            print(f"    NEW:   {l[:240]}")
    print(f"REGRESS {'FAILED' if new else 'OK'}: {new} new deviation(s) on {PLATFORM}")
    sys.exit(1 if new else 0)


if __name__ == "__main__":
    main()
