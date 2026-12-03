#!/usr/bin/env python3
"""Deep nesting: does each spock command check a spec whose one expression is nested N deep,
or abort with a stack overflow (P1-X, P1-Y)?

Writes one spec per (shape, N) and runs `spock check`, `spock test`, and with --gpu also
`spock check --gpu`, printing a table of ok / ABORT / exit codes. An ABORT at N <= --must-pass
is a finding, and makes the exit code 1.

Shapes: `or` (a || b || ...), `and`, `plus` (a + b + ...), `elif` (an `else if` chain in a
fn), `paren` (((x))), `not` (!!...!x, N pairs), `neg` (0 - (0 - (...))).

At 08419fc (macOS, default stacks) the first sizes that abort are:
  check  or/and 2,500-3,000, plus 2,600, neg 3,000, not 2,000 pairs; elif and paren pass 3,000
  test   or 600, plus 700, elif 1,000, neg 1,000, paren 2,000, not 600 pairs
`spock test` runs each model on a thread with Rust's default 2 MiB stack (test_cmd.rs:137),
the others on the 8 MiB main thread; spock_types' lowering recurses once per level
(lower.rs: expr -> expr_inner -> binary -> expr). With the main stack raised
(`ulimit -s unlimited` on Linux), check passes 100,000 `||` terms, but `check --gpu` aborts at
3,000 in the 16 MiB `spock-gpu-lower` thread (P1-Y); on default stacks, an `else if` chain that `check`
passes aborts `check --gpu` at 2,750 branches on Metal and 3,000 on CUDA.

usage: deep_nesting.py [--spock BIN] [--sizes 300,600,1000,2000,3000] [--shapes or,and,...]
                       [--gpu] [--must-pass N] [--out DIR]"""
import argparse, os, subprocess, sys, tempfile

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, isolate_cache  # noqa: E402

HEAD = """struct State { x: 0..=1, k: 0..=1 }
impl State {
    action init() -> State { State { x: 0, k: 0 } }
    action b(self) -> State { require self.k < 1; Self { ..self, k: 1 } }
"""
TAIL = """}
model m { init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; expect = ok; }
"""


def body(shape, n):
    """The fns of a spec whose invariant nests `shape` n deep; every one holds."""
    if shape == "or":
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


def run(cmd, timeout):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout"
    out = p.stdout + p.stderr
    if "overflowed its stack" in out:
        return "ABORT"
    return "ok" if p.returncode == 0 else f"rc{p.returncode}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--sizes", default="300,600,1000,2000,3000")
    ap.add_argument("--shapes", default="or,and,plus,elif,paren,not,neg")
    ap.add_argument("--gpu", action="store_true", help="also run `spock check --gpu`")
    ap.add_argument("--must-pass", type=int, default=0,
                    help="an ABORT at N <= this is a finding (exit 1); 0 reports only")
    ap.add_argument("--timeout", type=int, default=120)
    add_common_args(ap, "deep_nesting")
    a = ap.parse_args()
    isolate_cache()
    out = a.out or tempfile.mkdtemp(prefix="deep_nesting.")
    os.makedirs(out, exist_ok=True)
    cmds = {"check": ["check", "--no-cache"], "test": ["test", "--no-cache"]}
    if a.gpu:
        cmds["gpu"] = ["check", "--no-cache", "--gpu"]
    print(f"{'shape':6} {'n':>6}  " + "  ".join(f"{c:7}" for c in cmds), flush=True)
    bad = 0
    for shape in a.shapes.split(","):
        for n in (int(s) for s in a.sizes.split(",")):
            path = os.path.join(out, f"{shape}_{n}.spock")
            with open(path, "w") as f:
                f.write(HEAD + body(shape, n) + TAIL)
            cells = []
            for name, args in cmds.items():
                cmd = [a.spock, args[0], path] + args[1:]
                r = run(cmd, a.timeout)
                if r == "ABORT" and n <= a.must_pass:
                    bad += 1
                cells.append(r)
            print(f"{shape:6} {n:6}  " + "  ".join(f"{c:7}" for c in cells), flush=True)
    if a.must_pass:
        print(f"DEEP_NESTING {bad} abort(s) at N <= {a.must_pass}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
