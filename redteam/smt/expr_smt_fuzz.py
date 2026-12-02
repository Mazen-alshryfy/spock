#!/usr/bin/env python3
"""Expression fuzzer for the SMT encoder. Random typed expressions over a random initial
state (engine/gen.py, with a reference evaluator); each becomes `fn e<k>(self) -> Bool
{ expr == value }`, true in the only state (next = self). Then:
  model t, invariants e0..en (all true):
    FALSE-FAILURE (P1)  spock prove says some e<k> fails (its CTI is wrong)
    SPURIOUS (P1)       spock check --symbolic --depth 0 reports some e<k> violated
  model f, invariants n0..nn with n<k> = !e<k> (all false):
    PROVED-FALSE (P0)   spock prove neither fails nor gives up on some n<k>
  models c<j>, invariant !(e<5j> && .. && e<5j+4>) (false):
    MISSED (P0)         spock check --symbolic --depth 0 says ok (bisected to single e<k>)
  Expressions the encoder rejects are dropped. spock check must accept model t and reject
  model c0 (else ENGINE).

usage: expr_smt_fuzz.py FROM TO [--n 25] [--jobs N] [--spock BIN] [--out DIR]"""
import argparse, concurrent.futures as cf, json, os, random, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, os.path.join(HERE, "..", "engine"))
sys.setrecursionlimit(10000)
from common import add_common_args, isolate_cache, out_dir, run  # noqa: E402
from gen import Gen, SpockErr, TYPES  # noqa: E402
from expr_fuzz import FIELDS, rand_state, state_lit, cmp_lit  # noqa: E402

HEADER = "struct State { a: Int, b: Int, c: Int, s: Set<Int>, t: Set<Int>, q: Seq<Int>, r: Seq<Int>, m: Map<Int, Int> }\n"
A = None

def gen_exprs(seed, n):
    rng = random.Random(seed)
    g = Gen(rng)
    st = rand_state(rng)
    env = {f"self.{f}": t for f, t in FIELDS.items()}
    ev = {f"self.{f}": st[f] for f in FIELDS}
    out = []
    for _ in range(n * 3):
        if len(out) >= n:
            break
        ty = rng.choice(TYPES)
        try:
            src, f = g.gen(ty, 4, env)
            v = f(ev)
        except (SpockErr, RecursionError):
            continue
        if "sum(" in src:
            continue
        out.append(cmp_lit(src, v, ty))
    return st, out

def spec(st, preds, models, chunk=5):
    fns = "".join(f"    fn e{k}(self) -> Bool {{ {p} }}\n" for k, p in preds.items())
    fns += "".join(f"    fn n{k}(self) -> Bool {{ !self.e{k}() }}\n" for k in preds)
    ks = list(preds)
    for j in range(0, len(ks), chunk):
        conj = " && ".join(f"self.e{k}()" for k in ks[j:j + chunk])
        fns += f"    fn c{j // chunk}(self) -> Bool {{ !({conj}) }}\n"
    body = HEADER + "impl State {\n" + f"    action init() -> State {{ {state_lit(st)} }}\n" \
        + "    action next(self) -> State { self }\n" + fns + "}\n"
    for name, invs in models.items():
        body += f"model {name} {{ init = State::init; next = State::next; deadlock = false; invariants = [{', '.join(invs)}]; }}\n"
    return body

def all_models(preds, chunk=5):
    ks = list(preds)
    models = {"t": [f"State::e{k}" for k in ks], "f": [f"State::n{k}" for k in ks]}
    for j in range(0, len(ks), chunk):
        models[f"c{j // chunk}"] = [f"State::c{j // chunk}"]
    return models

def first_line_of_fns(text):
    return {i + 1: int(m.group(1)) for i, l in enumerate(text.splitlines())
            if (m := re.match(r"\s*fn e(\d+)\(self\)", l))}

def prove(path, model):
    return run([A.spock, "prove", path, "--model", model, "--timeout", str(A.solver_timeout), "--workers", "1"], 120)

def symbolic(path, model):
    return run([A.spock, "check", path, "--model", model, "--symbolic", "--depth", "0", "--timeout", str(A.solver_timeout)], 120)

def one(seed):
    st, exprs = gen_exprs(seed, A.n)
    preds = dict(enumerate(exprs))
    path = f"{A.outdir}/x_{seed}.spock"
    finds = []
    for _ in range(8):  # drop expressions the encoder rejects
        text = spec(st, preds, all_models(preds))
        open(path, "w").write(text)
        code, out, err = prove(path, "t")
        m = re.search(r"--> [^:]+:(\d+):\d+", out + err)
        if code == 150 and m:
            line = int(m.group(1))
            k = first_line_of_fns(text).get(line)
            if k is None:
                return seed, [("ENCODE-ERROR", (out + err).strip().splitlines()[0][:150])]
            preds.pop(k)
            continue
        break
    else:
        return seed, []
    if not preds:
        os.remove(path)
        return seed, []
    c_t, _, _ = run([A.spock, "check", path, "--model", "t", "--no-cache"], 60)
    c_f, _, _ = run([A.spock, "check", path, "--model", "c0", "--no-cache"], 60)
    if c_t != 0 or c_f != 12:
        finds.append(("ENGINE", f"check t={c_t} f={c_f}"))
    if code == 12:
        bad = sorted(set(int(k) for k in re.findall(r"doesn't (?:establish|preserve) State::e(\d+)", out)))
        finds.append(("FALSE-FAILURE", [exprs[k] for k in bad][:3]))
    s_code, s_out, _ = symbolic(path, "t")
    if s_code == 12:
        m = re.search(r"invariant State::e(\d+) is violated", s_out)
        finds.append(("SPURIOUS", exprs[int(m.group(1))] if m else s_out[:200]))
    p_code, p_out, p_err = prove(path, "f")
    if p_code != 150:
        failed = set(int(k) for k in re.findall(r"doesn't (?:establish|preserve) State::n(\d+)", p_out))
        unknown = set(int(k) for k in re.findall(r"unknown for [^\n]*State::n(\d+)", p_out + p_err))
        proved = [k for k in preds if k not in failed and k not in unknown]
        for k in proved[:4]:
            # Confirm alone: the multi-invariant report drops unknowns when anything fails.
            p1 = f"{A.outdir}/x_{seed}_n{k}.spock"
            open(p1, "w").write(spec(st, {k: preds[k]}, {"f": [f"State::n{k}"]}))
            c1, _, _ = prove(p1, "f")
            if c1 == 0:
                finds.append(("PROVED-FALSE", preds[k], p1))
            else:
                os.remove(p1)
    ks = list(preds)
    for j in range(0, len(ks), 5):
        sc, _, _ = symbolic(path, f"c{j // 5}")
        if sc != 0:
            continue
        culprits = []
        for k in ks[j:j + 5]:
            p1 = f"{A.outdir}/x_{seed}_e{k}.spock"
            open(p1, "w").write(spec(st, {k: preds[k]}, {"f": [f"State::n{k}"]}))
            if symbolic(p1, "f")[0] == 0:
                culprits.append((preds[k], p1))
            else:
                os.remove(p1)
        finds.append(("MISSED", culprits or f"chunk c{j // 5}, no single culprit"))
    if not finds:
        os.remove(path)
    return seed, finds

def main():
    global A
    ap = argparse.ArgumentParser()
    ap.add_argument("lo", type=int); ap.add_argument("hi", type=int)
    ap.add_argument("--n", type=int, default=25, help="expressions per seed")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--solver-timeout", type=int, default=5)
    add_common_args(ap, "expr_smt_fuzz")
    A = ap.parse_args()
    isolate_cache()
    A.outdir = out_dir("expr_smt_fuzz", A.out)
    with cf.ThreadPoolExecutor(A.jobs) as pool:
        for seed, finds in pool.map(one, range(A.lo, A.hi)):
            for f in finds:
                print(seed, f[0], json.dumps(f[1], default=str)[:600], flush=True)

if __name__ == "__main__":
    main()
