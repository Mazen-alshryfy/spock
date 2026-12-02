#!/usr/bin/env python3
"""Checks `spock prove`'s per-VC cache against runs without it.

For each model it runs `spock prove --json` three times: with SPOCK_NO_CACHE=1, with an
empty cache (cold), and again with the same cache (warm). Then it makes seeded mutants of
each spec (an integer literal +1/-1; `<=`/`>=`/`==`/`!=`/`&&`/`||` swapped), in a copy of the
spec's directory so `use` still resolves, and proves every model of each mutant twice: with
a copy of the warm cache, and without a cache. Unchanged obligations hit the cache, changed
ones must miss.

  P0 CACHE-FALSE-PROVED  a run with the cache proves a model that fails without it
  P2 CACHE-DIVERGES      the runs differ (outcome or counts) and neither has unknowns or
                         timed out; an unknown is timing, not the cache

Mutants that don't parse are skipped. Only flagged results are kept in results.jsonl.

  python3 redteam/smt/prove_cache_diff.py redteam/repros/smt --mutants 3 --jobs 2
"""
import argparse, json, os, random, re, shutil, sys, tempfile
import concurrent.futures as cf

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, no_triage, out_dir, run  # noqa: E402

OPS = {"<=": "<", ">=": ">", "==": "!=", "!=": "==", "&&": "||", "||": "&&"}
TOKEN = re.compile(r"==>|\.\.=|<=|>=|==|!=|&&|\|\||\b\d+\b")


def models_of(text):
    return re.findall(r"^\s*model\s+(\w+)", text, re.M)


def candidates(text):
    """Mutable token spans outside `//` comments, as (start, end, token)."""
    out = []
    pos = 0
    for line in text.splitlines(keepends=True):
        code = line.split("//", 1)[0]
        for m in TOKEN.finditer(code):
            tok = m.group(0)
            if tok not in ("==>", "..="):
                out.append((pos + m.start(), pos + m.end(), tok))
        pos += len(line)
    return out


def replacement(tok, rng):
    if not tok.isdigit():
        return OPS[tok]
    n = int(tok)
    return str(n + 1) if n == 0 or rng.random() < 0.5 else str(n - 1)


def prove(a, spec, model, env):
    code, out, err = run([a.spock, "prove", spec, "--model", model, "--timeout", str(a.timeout),
                          "--json"] + no_triage(a.spock), a.cap, env)
    if code == "timeout":
        return {"code": "timeout"}
    try:
        d = json.loads(out)
        return {"code": code, "kind": d["outcome"]["kind"], "proved": d.get("proved"),
                "failed": d.get("failed"), "unknown": d.get("unknown")}
    except ValueError:
        return {"code": code, "kind": "nojson", "message": (err.strip().splitlines() or [""])[0][:160]}


def judge(cached, plain):
    """Returns a finding name, or None."""
    if cached == plain:
        return None
    if cached.get("code") == 0 and plain.get("code") in (12, 13):
        return "P0 CACHE-FALSE-PROVED"
    noisy = any(r.get("code") in ("timeout", 15) or (r.get("unknown") or 0) > 0 for r in (cached, plain))
    return None if noisy else "P2 CACHE-DIVERGES"


def env_with(cache, no_cache, scratch):
    env = dict(os.environ, SPOCK_CACHE_DIR=cache or scratch)
    env.pop("SPOCK_NO_CACHE", None)
    if no_cache:
        env["SPOCK_NO_CACHE"] = "1"
    return env


def one_spec(a, spec, work):
    text = open(spec).read()
    models = models_of(text)
    if not models:
        return [], 0
    base = tempfile.mkdtemp(prefix="pcd-", dir=work)
    scratch = os.path.join(base, "scratch")
    cache = os.path.join(base, "cache")
    findings, runs = [], 0
    try:
        for m in models:
            plain = prove(a, spec, m, env_with(None, True, scratch))
            cold = prove(a, spec, m, env_with(cache, False, scratch))
            warm = prove(a, spec, m, env_with(cache, False, scratch))
            runs += 3
            for tag, r in (("cold", cold), ("warm", warm)):
                f = judge(r, plain)
                if f:
                    findings.append({"finding": f, "spec": spec, "model": m, "run": tag,
                                     "cached": r, "plain": plain})
        rng = random.Random(f"{a.seed}:{os.path.basename(spec)}")
        cands = candidates(text)
        for i, c in enumerate(rng.sample(range(len(cands)), min(a.mutants, len(cands)))):
            s, e, tok = cands[c]
            rep = replacement(tok, rng)
            mutated = text[:s] + rep + text[e:]
            mdir = os.path.join(base, f"m{i}")
            shutil.copytree(os.path.dirname(os.path.abspath(spec)), mdir,
                            ignore=shutil.ignore_patterns("*.jsonl", ".cti_*", "__pycache__"))
            mspec = os.path.join(mdir, os.path.basename(spec))
            open(mspec, "w").write(mutated)
            what = f"{text[s:e]} -> {rep} at line {text.count(chr(10), 0, s) + 1}"
            for m in models_of(mutated):
                plain = prove(a, mspec, m, env_with(None, True, scratch))
                runs += 1
                if plain.get("kind") == "nojson":
                    break  # the mutant doesn't parse or type-check: no model proves
                mcache = os.path.join(base, f"cache-m{i}-{m}")
                if os.path.isdir(cache):
                    shutil.copytree(cache, mcache)
                warm = prove(a, mspec, m, env_with(mcache, False, scratch))
                runs += 1
                f = judge(warm, plain)
                if f:
                    findings.append({"finding": f, "spec": spec, "model": m, "run": "mutant",
                                     "mutation": what, "cached": warm, "plain": plain})
                    keep = os.path.join(a.out, "mutants")
                    os.makedirs(keep, exist_ok=True)
                    shutil.copy(mspec, os.path.join(keep, f"{os.path.basename(spec)[:-6]}.m{i}.spock"))
                shutil.rmtree(mcache, ignore_errors=True)
    finally:
        shutil.rmtree(base, ignore_errors=True)
    return findings, runs


def specs_in(paths):
    for p in paths:
        if os.path.isdir(p):
            for root, _, files in os.walk(p):
                for f in sorted(files):
                    if f.endswith(".spock") and not f.startswith(".cti_"):
                        yield os.path.join(root, f)
        else:
            yield p


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("paths", nargs="+", help=".spock files or directories")
    add_common_args(ap, "prove_cache_diff")
    ap.add_argument("--mutants", type=int, default=3, help="mutants per spec (default 3)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--timeout", type=int, default=5, help="prove --timeout per query (default 5)")
    ap.add_argument("--cap", type=int, default=120, help="seconds per prove run (default 120)")
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    a.out = out_dir("prove_cache_diff", a.out)
    work = tempfile.mkdtemp(prefix="work-", dir=a.out)
    results = open(os.path.join(a.out, "results.jsonl"), "w")
    total, runs = 0, 0
    try:
        with cf.ThreadPoolExecutor(a.jobs) as ex:
            for findings, n in ex.map(lambda s: one_spec(a, s, work), list(specs_in(a.paths))):
                runs += n
                for f in findings:
                    total += 1
                    results.write(json.dumps(f) + "\n"); results.flush()
                    print(f"{f['finding']}: {f['spec']} --model {f['model']} ({f['run']}"
                          f"{', ' + f['mutation'] if 'mutation' in f else ''}): "
                          f"cached {f['cached']} vs plain {f['plain']}", flush=True)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(json.dumps({"prove_runs": runs, "findings": total}))
    sys.exit(1 if total else 0)


if __name__ == "__main__":
    main()
