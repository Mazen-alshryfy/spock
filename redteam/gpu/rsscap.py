#!/usr/bin/env python3
"""rsscap.py CAP_MB SECS cmd...: run cmd, kill its process group when its RSS passes CAP_MB or after SECS.
Prints `rsscap: rc=... peak_mb=... secs=... killed=rss|time|no` on stderr."""
import os, signal, subprocess, sys, time
cap, secs, cmd = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3:]
p = subprocess.Popen(cmd, start_new_session=True)
t0, peak, killed = time.time(), 0, "no"
while p.poll() is None:
    out = subprocess.run(["ps", "-o", "rss=", "-p", str(p.pid)], capture_output=True, text=True).stdout.strip()
    rss = int(out) // 1024 if out.isdigit() else 0
    peak = max(peak, rss)
    if rss > cap or time.time() - t0 > secs:
        killed = "rss" if rss > cap else "time"
        os.killpg(p.pid, signal.SIGKILL); p.wait(); break
    time.sleep(0.1)
print(f"rsscap: rc={p.returncode} peak_mb={peak} secs={time.time() - t0:.1f} killed={killed}", file=sys.stderr)
