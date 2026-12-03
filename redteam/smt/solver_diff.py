#!/usr/bin/env python3
"""Compares `spock prove` under z3 and cvc5, obligation by obligation.

Both solvers answer nearly the same verification conditions (cvc5 gets standard SMT-LIB in
place of z3's lambdas and `(_ map ...)`, and z3 alone gets the total maps it proves as extra
lemmas), so an obligation one proves and the other fails needs a look. For each model it runs
`spock prove --json` with `--solver z3` and with `--solver cvc5`, matches obligations by label,
replays each disputed failure's CTI through spock trace (as cti_replay.py does, evaluation
failures included), and asks `spock check` whether the target fails in a reachable state:

  P0 SOLVERS-DISAGREE            one solver proves an obligation the other fails, and check
                                 violates its target (or stops on an evaluation error, for an
                                 evaluation failure): the proof is false
  P1 SOLVERS-DISAGREE-UNCONFIRMED one solver proves an obligation the other fails, the CTI
                                 replays (or wasn't decoded), and check doesn't finish: no
                                 verdict either way
  P2 SOLVERS-CTI-WRONG           the failing solver's CTI doesn't replay (the replay's verdict
                                 is attached): its failure stands, but its counterexample is wrong
  P2 SOLVER-ERROR                a run fails with a raw solver error ("solver error", "solver
                                 exited unexpectedly") or a panic

A disputed obligation whose CTI replays while check explores every state without failing it is
a counterexample outside the reachable states, which one solver's lemmas or completeness rule
out: tallied, not flagged.

An unknown on either side is incompleteness or a timeout, not a finding; so is a model the
encoder refuses for both. The two runs may count different obligations (cvc5 gets its own
encoding, and total maps z3 proves can discharge key checks statically), so obligations are
compared by label; an obligation counts as proved by the other solver only if that run asked
as many obligations or proved all of its own. Only findings are kept, in results.jsonl.

  python3 redteam/smt/solver_diff.py specs redteam/repros/smt --jobs 2
"""
import argparse, collections, json, os, sys
import concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, HERE)
from common import add_common_args, isolate_cache, no_triage, out_dir, panicked, run  # noqa: E402
import cti_replay  # noqa: E402

SOLVERS = ("z3", "cvc5")


def models_of(spec):
    import re
    return re.findall(r"^\s*model\s+(\w+)", open(spec).read(), re.M)


def prove(a, spec, model, solver):
    code, out, err = run([a.spock, "prove", spec, "--model", model, "--solver", solver, "--json",
                          "--timeout", str(a.timeout), "--workers", "1"] + no_triage(a.spock), a.cap)
    r = {"code": code}
    if code == "timeout":
        return r
    if panicked(err):
        r["panic"] = err.strip()[-300:]
    try:
        d = json.loads(out)
    except ValueError:
        r["message"] = (err.strip().splitlines() or [""])[0][:300]
        return r
    r.update(kind=d["outcome"]["kind"], message=(d["outcome"].get("message") or "")[:300],
             obligations=d.get("obligations"), proved=d.get("proved"),
             failures=d.get("failures") or [], unknowns=d.get("unknowns") or [])
    return r


def solver_error(r):
    text = " ".join(str(r.get(k) or "") for k in ("message", "panic"))
    return bool(r.get("panic")) or "solver error" in text or "solver exited unexpectedly" in text


def summary(r):
    return {k: r.get(k) for k in ("code", "kind", "obligations", "proved", "message")
            if r.get(k) is not None} | {"failed": len(r.get("failures") or []),
                                        "unknown": len(r.get("unknowns") or [])}


def one_model(a, spec, model):
    runs = {s: prove(a, spec, model, s) for s in SOLVERS}
    findings = []
    checks = {}
    for s, r in runs.items():
        if solver_error(r):
            findings.append({"finding": "P2 SOLVER-ERROR", "solver": s, "run": summary(r)})
    answered = {s: r for s, r in runs.items() if "failures" in r}
    if len(answered) < 2:
        return runs, findings
    status = {}
    for s, r in answered.items():
        failed = collections.Counter(f.get("label") for f in r["failures"])
        unknown = collections.Counter(u.get("label") for u in r["unknowns"])
        status[s] = (failed, unknown)
    for s, other in (("z3", "cvc5"), ("cvc5", "z3")):
        failed, _ = status[s]
        o_failed, o_unknown = status[other]
        # The JSON lists failures and unknowns, not proved obligations: an obligation the other
        # run doesn't list is proved there only if that run asked it, i.e. it asked as many
        # obligations, or proved all of its own (a run can stop early, e.g. at a constant).
        o = answered[other]
        if o["obligations"] != answered[s]["obligations"] and o.get("kind") != "proved":
            continue
        for n, f in enumerate(answered[s]["failures"]):
            label = f.get("label")
            if o_failed[label] or o_unknown[label]:
                continue  # the other solver fails it too, or gives up: no disagreement
            verdict = replay(a, spec, model, f, f"{s}{n}")
            item = {"label": label, "fails_with": s, "proves_with": other,
                    "replay": "replays" if verdict == () else verdict,
                    "failure": {k: f.get(k) for k in ("kind", "label", "pre", "post")}}
            if isinstance(verdict, list):
                findings.append({"finding": "P2 SOLVERS-CTI-WRONG"} | item)
                continue
            truth = checked(a, spec, model, checks)
            item["check"] = truth.get("summary")
            if truth.get("complete") and not fails_target(truth, f):
                runs["_outside"] = runs.get("_outside", 0) + 1
                continue
            findings.append({"finding": "P0 SOLVERS-DISAGREE" if fails_target(truth, f)
                             else "P1 SOLVERS-DISAGREE-UNCONFIRMED"} | item)
    return runs, findings


def checked(a, spec, model, cache):
    """`spock check` on the model, once per model: complete, and what it reported."""
    if "result" not in cache:
        code, out, err = run([a.spock, "check", spec, "--model", model, "--json", "--no-cache"],
                             a.cap)
        try:
            d = json.loads(out)
        except ValueError:
            cache["result"] = {"complete": False, "summary": f"check: {code}"}
            return cache["result"]
        o = d.get("outcome") or {}
        cache["result"] = {"complete": o.get("kind") in ("ok", "invariant", "step_property",
                                                          "error", "deadlock", "property"),
                           "outcome": o, "summary": json.dumps(o)[:200]}
    return cache["result"]


def fails_target(truth, f):
    """Whether check's outcome fails the disputed obligation's target."""
    o = truth.get("outcome") or {}
    kind, label = o.get("kind"), f.get("label") or ""
    if "evaluation well-defined" in label:
        return kind == "error"
    name = label.rsplit(" ", 1)[-1].split("#")[0]
    if label.endswith("State types"):
        return kind == "invariant" and (o.get("name") or "").startswith("State.")
    return kind in ("invariant", "step_property") and o.get("name") == name


def replay(a, spec, model, f, tag):
    """cti_replay's verdict on one failure: () when it replays, a tuple when it finds a problem,
    or a string saying why it wasn't replayed."""
    ns = argparse.Namespace(spock=a.spock, timeout=a.timeout)
    try:
        r = cti_replay.replay(ns, spec, model, f, tag, a.work)
    except cti_replay.Skip as e:
        return f"not replayed: {e}"
    if r is None:
        return "not replayed (no decoded state, or a kind cti_replay skips)"
    return list(r) if r else ()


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
    add_common_args(ap, "solver_diff")
    ap.add_argument("--timeout", type=int, default=10, help="prove --timeout per query (default 10)")
    ap.add_argument("--cap", type=int, default=300, help="seconds per prove run (default 300)")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--only", default="", help="only models whose 'spec:model' contains this")
    a = ap.parse_args()
    isolate_cache()
    a.out = out_dir("solver_diff", a.out)
    a.work = os.path.join(a.out, "replays")
    os.makedirs(a.work, exist_ok=True)
    jobs = [(s, m) for s in specs_in(a.paths) for m in models_of(s) if a.only in f"{s}:{m}"]
    results = open(os.path.join(a.out, "results.jsonl"), "w")
    tally = collections.Counter()
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for (spec, model), (runs, findings) in zip(jobs, ex.map(lambda j: one_model(a, *j), jobs)):
            tally[" / ".join(str(runs[s].get("kind") or runs[s].get("code")) for s in SOLVERS)] += 1
            tally["(disputed, CTI outside the reachable states)"] += runs.get("_outside", 0)
            for f in findings:
                tally["findings"] += 1
                f = {"spec": spec, "model": model} | f
                results.write(json.dumps(f) + "\n"); results.flush()
                what = f.get("label") or json.dumps(f.get("run") or f.get("cvc5"))[:160]
                print(f"{f['finding']}: {spec} --model {model}: {what}", flush=True)
    print("z3 / cvc5 outcome: count")
    for k, n in sorted(tally.items()):
        if k != "findings":
            print(f"  {k}: {n}")
    print(f"{tally['findings']} finding(s); details in {os.path.join(a.out, 'results.jsonl')}")
    sys.exit(1 if tally["findings"] else 0)


if __name__ == "__main__":
    main()
