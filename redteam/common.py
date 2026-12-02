"""Shared helpers for the red-team tools: find the spock binary, isolate the cache, run
spock with a timeout and parse its JSON, and pick an output directory.

Every tool takes --spock BIN (default: $SPOCK, else <repo>/target/release/spock) and
--out DIR (default: <repo>/target/redteam/<tool>). Each run gets its own SPOCK_CACHE_DIR
unless you set one, so fuzzing never reads or fills your cache."""
import argparse, json, os, shutil, signal, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

def repo_root():
    d = HERE
    while d != os.path.dirname(d):
        if os.path.isdir(os.path.join(d, "crates")) and os.path.exists(os.path.join(d, "Cargo.toml")):
            return d
        d = os.path.dirname(d)
    return None

def default_spock():
    if os.environ.get("SPOCK"):
        return os.environ["SPOCK"]
    root = repo_root()
    return os.path.join(root, "target", "release", "spock") if root else "spock"

def out_dir(tool, given=None):
    root = repo_root() or tempfile.gettempdir()
    d = given or os.path.join(root, "target", "redteam", tool)
    os.makedirs(d, exist_ok=True)
    return d

def isolate_cache():
    if "SPOCK_CACHE_DIR" not in os.environ:
        os.environ["SPOCK_CACHE_DIR"] = tempfile.mkdtemp(prefix="spock-redteam-cache-")

def existing_binary(path):
    found = path if os.path.sep in path else shutil.which(path)
    if not found or not os.access(found, os.X_OK):
        raise argparse.ArgumentTypeError(
            f"no spock binary at {path}: build one with `cargo gc build --release -p spock-cli`, "
            "or pass --spock / set $SPOCK")
    return os.path.abspath(found)

def add_common_args(ap, tool):
    ap.add_argument("--spock", default=default_spock(), type=existing_binary,
                    help="spock binary (default: $SPOCK or target/release/spock)")
    ap.add_argument("--out", default=None, help=f"output directory (default: target/redteam/{tool})")

def run(cmd, timeout, env=None):
    """Runs cmd in a process group of its own; returns (exit code or 'timeout', stdout, stderr).

    On a timeout the whole group is killed, so the z3 processes spock started die with it: z3
    can run past its own :timeout, and killing spock alone leaves it spinning at full CPU."""
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env,
                         start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.communicate()
        return "timeout", "", ""

def run_json(cmd, timeout, env=None):
    """Runs a spock command with --json; returns (parsed dict or None, exit code, stderr)."""
    code, out, err = run(cmd, timeout, env)
    try:
        return json.loads(out), code, err
    except ValueError:
        return None, code, err

def check_only_error(message):
    """An evaluation error that only spock check reports, by design: RFD0009 ("Integer
    semantics") makes prove and --symbolic use unbounded Int, so integer overflow outside a
    constant's definition is documented, not a finding."""
    return "integer overflow" in message and "evaluating the constant" not in message

def panicked(stderr):
    return "panicked" in stderr or "RUST_BACKTRACE" in stderr

_TRIAGE = {}

def no_triage(spock):
    """`--triage-depth 0` when this spock's prove triages CTIs (since 04741d3), else nothing.
    The triage searches for each failure's pre-state from init, which can take seconds per
    failure; only differential.py, which judges it, keeps it on."""
    if spock not in _TRIAGE:
        _, out, _ = run([spock, "prove", "--help"], 30)
        _TRIAGE[spock] = ["--triage-depth", "0"] if "--triage-depth" in out else []
    return _TRIAGE[spock]
