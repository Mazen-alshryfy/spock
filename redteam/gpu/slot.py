"""The shared GPU slot. On a Mac shared by several sessions, every GPU job runs inside it so
they don't compete for the GPU (and the timings mean something): `slot/gpu-run` holds a
lockf(1) lock on /tmp/axo-gpu.lock while the command runs (the kernel drops it when the process
dies, so it can't go stale), and `slot/with-timeout` kills the command's process group after a
deadline (exit 124) and prints its wall clock and load averages, so the wait for the slot isn't
timed. Keep each hold to a few minutes: long runs go in chunks (fuzz_chunks.py).

  SPOCK_GPU_WHO   label prefix shown in /tmp/axo-gpu.holder (default `redteam`)
  SPOCK_GPU_RUN   path of gpu-run, or `off` on a machine of your own
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def _tool(name):
    shared = f"/tmp/axo-gpu/{name}"
    return shared if os.path.exists(shared) else os.path.join(HERE, "slot", name)


def wrap(label, deadline, cmd):
    """cmd inside the slot (unless SPOCK_GPU_RUN=off) and under with-timeout DEADLINE seconds.
    On Linux, without a shared gpu-run, the slot is `flock /tmp/axo-gpu.lock` (no holder file)."""
    timed = [sys.executable, os.path.join(HERE, "slot", "with-timeout"), str(deadline)] + list(cmd)
    if os.path.exists("/tmp/axo-gpu/with-timeout"):
        timed = ["/tmp/axo-gpu/with-timeout", str(deadline)] + list(cmd)
    run = os.environ.get("SPOCK_GPU_RUN")
    if run == "off":
        return timed
    if run is None and not os.path.exists("/tmp/axo-gpu/gpu-run") and sys.platform.startswith("linux"):
        return ["flock", "/tmp/axo-gpu.lock"] + timed
    run = run or _tool("gpu-run")
    return [run, f"{os.environ.get('SPOCK_GPU_WHO', 'redteam')}: {label}"] + timed


# with-timeout's report, in either format: this directory's slot/with-timeout prints
#   with-timeout: load_start=1.00,2.00,3.00
#   with-timeout: wall_ms=123.4
# and a shared /tmp/axo-gpu/with-timeout may print one line, `wall_ms=123 load_start=1.00 rc=0`.
_WALL = re.compile(r"^(?:with-timeout: )?wall_ms=([0-9.]+)")
_LOAD = re.compile(r"(?:^with-timeout: |\s)load_start=([0-9.,]+)")


def wall_ms(stderr):
    """with-timeout's measurement of the command itself, or None."""
    ms = [m.group(1) for m in map(_WALL.search, (stderr or "").splitlines()) if m]
    return float(ms[-1]) if ms else None


def load_start(stderr):
    """The load averages when the command started (1, 5 and 15 minutes, or just 1), or None."""
    ms = [m.group(1) for m in map(_LOAD.search, (stderr or "").splitlines()) if m]
    return [float(x) for x in ms[-1].split(",") if x] if ms else None
