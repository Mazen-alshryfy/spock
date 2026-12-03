#!/usr/bin/env python3
"""Deep nesting: does each spock command check a spec whose one expression is nested N deep,
or abort with a stack overflow (P1-X, P1-Y)?

Writes one spec per (shape, N) and runs `spock check`, `spock test`, and with --gpu also
`spock check --gpu`, printing a table of ok / ABORT / exit codes. An ABORT at N <= --must-pass
is a finding, and makes the exit code 1.

Shapes, in an invariant's fn: `or` (a || b || ...), `and`, `plus` (a + b + ...), `elif` (an
`else if` chain), `paren` (((x))), `not` (!!...!x, N pairs), `neg` (0 - (0 - (...))), `call`
(self.id(self.id(...))), `tuple` (((x, 0).0, 0).0), `lets` (let a1 = a0 + 0; ... N lets),
`pattern` (let ((a, _), _) = ((x, 0), 0)), `ptype` (an unused fn's ((0..=1, 0..=1), 0..=1)
parameter).
In the next action: `steplets` (N lets), `ifstep` (N nested if steps), `elifstep` (an
`else if` chain of steps), `anystep` (N nested any { }).

Columns: check and test, then --gpu (check --gpu), --prove (prove --timeout 5), --symbolic
(check --symbolic --depth 2) and --wasm PKG (spock_wasm's check() in node, a fresh instance per
spec; PKG holds wasm-bindgen's nodejs bindings, see redteam/wasm) when asked. A cell is ok, rcN for another exit code (prove's 12
is a failed induction, not a crash), limit for a clean "nested deeper than" diagnostic (exit
150, since f5d9673), ABORT for a stack overflow, SIGn for another signal (the slot's
with-timeout reports SIGKILL as rc 247), RSS past --max-rss-mb (rsscap.py), or timeout; in the
wasm column, RANGE for a RangeError (V8's stack: it poisons the instance, P1-Z) and TRAP for a
RuntimeError. ABORT, SIG, RSS, RANGE and TRAP at N <= --must-pass are findings.

At 2ba44b0 a `pattern` of 300 levels takes `check --gpu` past 4 GB in a second (spock_gpu's
lowering copies its whole environment of symbolic values at each `let`, lower.rs:2938, so a
chain of n lets over values n deep costs n^3; 1,000 levels was SIGKILLed at 6.2 GB): run --gpu
with --max-rss-mb.

At 08419fc (macOS, default stacks) the first sizes that abort are:
  check  or/and 2,500-3,000, plus 2,600, neg 3,000, not 2,000 pairs; elif and paren pass 3,000
  test   or 600, plus 700, elif 1,000, neg 1,000, paren 2,000, not 600 pairs
`spock test` runs each model on a thread with Rust's default 2 MiB stack (test_cmd.rs:137),
the others on the 8 MiB main thread; spock_types' lowering recurses once per level
(lower.rs: expr -> expr_inner -> binary -> expr). With the main stack raised
(`ulimit -s unlimited` on Linux), check passes 100,000 `||` terms, but `check --gpu` aborts at
3,000 in the 16 MiB `spock-gpu-lower` thread (P1-Y); on default stacks, an `else if` chain that `check`
passes aborts `check --gpu` at 2,750 branches on Metal and 3,000 on CUDA.

Since dec9423 and f5d9673 (stacker in the front end and spock_ir, 16 MiB `spock test` threads,
and MAX_EXPR_DEPTH: 12,000 levels on native targets, 512 in wasm), the front end no longer
aborts: past the limit it says "expression is nested deeper than 12000 levels", exit 150.

usage: deep_nesting.py [--spock BIN] [--sizes 300,600,1000,2000,3000] [--shapes or,and,...]
                       [--gpu] [--prove] [--symbolic] [--wasm PKG] [--must-pass N] [--out DIR]"""
import argparse, os, re, subprocess, sys, tempfile

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "gpu"))
from common import add_common_args, isolate_cache  # noqa: E402
import slot  # noqa: E402  (the GPU runs hold the shared slot)

HEAD = """struct State { x: 0..=1, k: 0..=1 }
impl State {
    action init() -> State { State { x: 0, k: 0 } }
"""
TAIL = """}
model m { init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; expect = ok; }
"""


ACTION_B = "    action b(self) -> State { require self.k < 1; Self { ..self, k: 1 } }\n"
DONE = "Self { ..self, k: 1 }"


def body(shape, n):
    """The fns and the next action of a spec that nests `shape` n deep; every invariant holds."""
    if shape in STEP_SHAPES:
        return "    fn inv(self) -> Bool { self.x >= 0 }\n" + step_action(shape, n)
    return expr_fns(shape, n) + ACTION_B


def step_action(shape, n):
    if shape == "steplets":
        s = "let a0 = self.x; " + "".join(f"let a{i + 1} = a{i} + 0; " for i in range(n)) + DONE
    elif shape == "ifstep":
        s = DONE
        for _ in range(n):
            s = f"if self.x == 0 {{ {s} }} else {{ {DONE} }}"
    elif shape == "elifstep":
        s = f"if self.x == 5 {{ {DONE} }}" + "".join(
            f" else if self.x == {i + 6} {{ {DONE} }}" for i in range(n)) + f" else {{ {DONE} }}"
    elif shape == "anystep":
        s = DONE
        for _ in range(n):
            s = f"any {{ {s}, {DONE} }}"
    return f"    action b(self) -> State {{ require self.k < 1; {s} }}\n"


STEP_SHAPES = ("steplets", "ifstep", "elifstep", "anystep")


def expr_fns(shape, n):
    if shape == "call":
        e = "self.id(" * n + "self.x" + ")" * n + " >= 0"
        return f"    fn id(self, v: Int) -> Int {{ v }}\n    fn inv(self) -> Bool {{ {e} }}\n"
    if shape == "ptype":
        t = "0..=1"
        for _ in range(n):
            t = f"({t}, 0..=1)"
        return f"    fn deep(self, v: {t}) -> Bool {{ true }}\n    fn inv(self) -> Bool {{ self.x >= 0 }}\n"
    if shape == "pattern":
        pat, val = "a", "self.x"
        for _ in range(n):
            pat, val = f"({pat}, _)", f"({val}, 0)"
        e = f"let {pat} = {val}; a >= 0"
    elif shape == "tuple":
        e = "(" * n + "self.x" + ", 0).0" * n + " >= 0"
    elif shape == "lets":
        e = "let a0 = self.x; " + "".join(f"let a{i + 1} = a{i} + 0; " for i in range(n)) + f"a{n} >= 0"
    elif shape == "or":
        e = " || ".join(f"self.x == {i % 2}" for i in range(n))
    elif shape == "and":
        e = " && ".join(f"self.x <= {1 + i % 2}" for i in range(n))
    elif shape == "plus":
        e = "(self.x" + " + self.x" * n + ") >= 0"
    elif shape == "elif":
        chain = "if self.x == 5 { 0 }" + "".join(
            f" else if self.x == {i + 6} {{ {i % 2} }}" for i in range(n)) + " else { 1 }"
        return f"    fn f(self) -> Int {{ {chain} }}\n    fn inv(self) -> Bool {{ self.f() >= 0 }}\n"
    elif shape == "paren":
        e = "(" * n + "self.x" + ")" * n + " >= 0"
    elif shape == "not":
        e = "!" * (2 * n) + "(self.x >= 0)"
    elif shape == "neg":
        e = "(" + "0 - (" * n + "self.x" + ")" * n + ") <= 1"
    else:
        raise SystemExit(f"unknown shape {shape}")
    return f"    fn inv(self) -> Bool {{ {e} }}\n"


WASM_JS = r"""
const fs = require("fs"), path = require("path");
const { check } = require(path.resolve(process.argv[1], "spock_wasm.js"));
try {
  const o = JSON.parse(check(fs.readFileSync(process.argv[2], "utf8"), "{}")).outcome || {};
  console.log(`WASM ${o.kind === "ok" ? "ok" : "report " + o.kind}: ${String(o.message || "").slice(0, 200)}`);
}
catch (e) { console.log("WASM THREW " + e.constructor.name + ": " + String(e.message).slice(0, 200)); }
"""


RSSCAP = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "gpu", "rsscap.py")


def run(cmd, timeout):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout"
    out = p.stdout + p.stderr
    rc = p.returncode
    cap = re.search(r"rsscap: rc=(-?\d+) peak_mb=\d+ secs=[\d.]+ killed=(\w+)", p.stderr)
    if cap:
        if cap.group(2) == "rss":
            return "RSS"
        if cap.group(2) == "time":
            return "timeout"
        rc = int(cap.group(1))
    if rc in (137, 247):
        rc = -9
    if "overflowed its stack" in out or "stack overflow" in out:
        return "ABORT"
    if rc < 0:
        return f"SIG{-rc}"
    if out.startswith("WASM "):
        if "nested deeper than" in out:
            return "limit"
        if out.startswith("WASM ok"):
            return "ok"
        if out.startswith("WASM report"):
            return out.split()[2].rstrip(":")  # another outcome: the cell names it
        return "RANGE" if "RangeError" in out else "TRAP" if "RuntimeError" in out else "threw"
    if rc != 0 and "nested deeper than" in out:
        return "limit"  # check and prove exit 150; test exits 1, a model that failed to load
    return "ok" if rc == 0 else f"rc{rc}"


BAD = ("ABORT", "SIG", "RSS", "RANGE", "TRAP")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--sizes", default="300,600,1000,2000,3000")
    ap.add_argument("--shapes", default="or,and,plus,elif,paren,not,neg,call,tuple,lets,pattern,"
                                        "ptype,steplets,ifstep,elifstep,anystep")
    ap.add_argument("--gpu", action="store_true", help="also run `spock check --gpu`")
    ap.add_argument("--prove", action="store_true", help="also run `spock prove` (needs z3)")
    ap.add_argument("--symbolic", action="store_true", help="also run `spock check --symbolic`")
    ap.add_argument("--wasm", default=None, metavar="PKG", help="also run spock_wasm's check() in node")
    ap.add_argument("--must-pass", type=int, default=0,
                    help="an ABORT at N <= this is a finding (exit 1); 0 reports only")
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--max-rss-mb", type=int, default=0,
                    help="kill a command past this RSS (gpu/rsscap.py) and report RSS; 0: no cap")
    add_common_args(ap, "deep_nesting")
    a = ap.parse_args()
    isolate_cache()
    out = a.out or tempfile.mkdtemp(prefix="deep_nesting.")
    os.makedirs(out, exist_ok=True)
    cmds = {"check": ["check", "--no-cache"], "test": ["test", "--no-cache"]}
    if a.gpu:
        cmds["gpu"] = ["check", "--no-cache", "--gpu"]
    if a.prove:
        cmds["prove"] = ["prove", "--no-cache", "--timeout", "5", "--triage-depth", "0"]
    if a.symbolic:
        cmds["symbolic"] = ["check", "--no-cache", "--symbolic", "--depth", "2"]
    if a.wasm:
        cmds["wasm"] = None
    print(f"{'shape':8} {'n':>6}  " + "  ".join(f"{c:8}" for c in cmds), flush=True)
    bad = 0
    for shape in a.shapes.split(","):
        for n in (int(s) for s in a.sizes.split(",")):
            path = os.path.join(out, f"{shape}_{n}.spock")
            with open(path, "w") as f:
                f.write(HEAD + body(shape, n) + TAIL)
            cells = []
            for name, args in cmds.items():
                cmd = ["node", "-e", WASM_JS, a.wasm, path] if name == "wasm" else [a.spock, args[0], path] + args[1:]
                if a.max_rss_mb:
                    cmd = [sys.executable, RSSCAP, str(a.max_rss_mb), str(a.timeout)] + cmd
                if name == "gpu":
                    cmd = slot.wrap(f"deep_nesting {shape} {n}", a.timeout, cmd)
                r = run(cmd, a.timeout + 30)
                if r.startswith(BAD) and n <= a.must_pass:
                    bad += 1
                cells.append(r)
            print(f"{shape:8} {n:6}  " + "  ".join(f"{c:8}" for c in cells), flush=True)
    if a.must_pass:
        print(f"DEEP_NESTING {bad} abort(s) at N <= {a.must_pass}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
