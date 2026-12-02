#!/usr/bin/env python3
"""Replays spock prove's counterexamples through spock trace, to catch wrong CTIs.

For each failure of `spock prove SPEC --model M --json` that names a predicate, it copies the
spec with one more init action, `__cti_init`, returning the CTI's pre-state (or, for an
initiation failure, its initial state) as a literal, and one more model, `__cti`: M with that
init and only the failing target checked. Then `spock trace` replays [pre, post]:
  CTI-NOT-A-STEP (P2)     the post-state isn't a successor of the pre-state by the named step
  CTI-PRE-VIOLATES (P2)   the pre-state already violates the target (it must satisfy it), or is
                          outside its types
  CTI-NO-VIOLATION (P2)   the post-state satisfies the target
  CTI-STEP-UNDEFINED (P3) check can't take the step: evaluating it from the pre-state fails
                          (prove's consecution doesn't assume the action is well-defined,
                          which its own obligation proves)
  CTI-PRE-UNDEFINED (P3)  evaluating the target (or the types) at the pre-state fails, so check
                          could never reach it (since 896dacf prove assumes wd(Ind)(s_cur) only
                          in its well-definedness tasks, not in consecution), or at an initial
                          state, where prove reports the evaluation failure too
  WD-CTI-NO-ERROR (P2)    an evaluation (well-definedness) failure "X evaluation well-defined:
                          ..." whose pre-state evaluates fine: spock trace takes a step of the
                          action X from it (or finds it disabled), or evaluates the predicate X
                          at it, without an evaluation error
CTI-REPLAY-ERROR (TOOL) means spock trace couldn't load the replay copy: a bug of this tool.
A failure prove calls "doesn't preserve State types" must replay to a type error, a step
property to that step property, and an evaluation failure of an action or of a one-state
predicate to an evaluation error. Choose witnesses and refinement aren't replayed. A spec can't name a model's atoms, so a state with atoms is built under one `any`
binder per atom, pairwise distinct within a type; spock trace picks the branch that matches.

usage: cti_replay.py SPEC|DIR... [--model M] [--timeout 10] [--spock BIN] [--out DIR]"""
import argparse, json, os, re, shutil, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
from common import add_common_args, isolate_cache, no_triage, out_dir, run  # noqa: E402


class Skip(Exception):
    pass


# ---- types ----------------------------------------------------------------------------------

def strip_comments(src):
    return re.sub(r"//[^\n]*", "", src)


def tokenize(s):
    return re.findall(r"::|\.\.=|\.\.|->|-?\d+|[A-Za-z_]\w*|[<>(),{}|:;=\[\]]", s)


class TypeParser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def eat(self, tok=None):
        x = self.peek()
        if tok is not None and x != tok:
            raise Skip(f"type syntax: expected {tok}, found {x}")
        self.i += 1
        return x

    def path(self):
        p = [self.eat()]
        while self.peek() == "::":
            self.eat()
            p.append(self.eat())
        return "::".join(p)

    def ty(self):
        if self.peek() == "(":
            self.eat("(")
            items = [self.ty()]
            while self.peek() == ",":
                self.eat()
                items.append(self.ty())
            self.eat(")")
            return ("tuple", items) if len(items) > 1 else items[0]
        if self.peek() is not None and (re.fullmatch(r"-?\d+", self.peek()) or self.peek(1) in ("..", "..=")):
            self.eat()
            self.eat()  # .. or ..=
            self.eat()
            return ("int",)
        name = self.path()
        if self.peek() in ("..", "..="):  # N..=M with a constant
            self.eat()
            self.eat()
            return ("int",)
        args = []
        if self.peek() == "<":
            self.eat("<")
            args.append(self.ty())
            while self.peek() == ",":
                self.eat()
                args.append(self.ty())
            self.eat(">")
        return ("name", name, args)


class Types:
    """The struct, variant, alias, atom and abstract types of a spec and the modules it uses."""

    def __init__(self, path):
        self.defs = {}
        self.load(path, "")

    def load(self, path, prefix):
        src = strip_comments(open(path).read())
        for mod in re.findall(r"^\s*use\s+(\w+)\s*;", src, re.M):
            mp = os.path.join(os.path.dirname(path), mod + ".spock")
            if os.path.exists(mp) and not any(k.startswith(mod + "::") for k in self.defs):
                self.load(mp, mod + "::")
        for m in re.finditer(r"\bstruct\s+(\w+)\s*\{", src):
            body = balanced(src, m.end() - 1)
            self.defs[prefix + m.group(1)] = ("struct", prefix, self.fields(body, prefix))
        for m in re.finditer(r"\btype\s+(\w+)\s*(=|;)", src):
            name = prefix + m.group(1)
            if m.group(2) == ";":
                self.defs[name] = ("abstract",)
                continue
            rhs = decl_rhs(src, m.end())
            if rhs.startswith("{"):
                self.defs[name] = ("atoms",)
            elif rhs.startswith("|"):
                self.defs[name] = ("variant", prefix, self.ctors(rhs, prefix))
            else:
                self.defs[name] = ("alias", prefix, TypeParser(tokenize(rhs)).ty())

    def fields(self, body, prefix):
        out = []
        for part in split_top(body, ","):
            if ":" in part:
                f, t = part.split(":", 1)
                out.append((f.strip(), (prefix, TypeParser(tokenize(t)).ty())))
        return out

    def ctors(self, rhs, prefix):
        out = {}
        for part in split_top(rhs, "|"):
            part = part.strip()
            if not part:
                continue
            m = re.match(r"(\w+)\s*(.*)$", part, re.S)
            name, rest = m.group(1), m.group(2).strip()
            if rest.startswith("("):
                inner = rest[1:rest.rindex(")")]
                out[name] = ("tuple", [(prefix, TypeParser(tokenize(x)).ty()) for x in split_top(inner, ",")])
            elif rest.startswith("{"):
                out[name] = ("struct", self.fields(rest[1:rest.rindex("}")], prefix))
            else:
                out[name] = ("unit",)
        return out

    def resolve(self, prefix, name):
        for cand in ([prefix + name, name] if prefix else [name]):
            if cand in self.defs:
                return cand
        raise Skip(f"unknown type {name}")


def decl_rhs(src, start):
    """The right-hand side of `type X = ...` from `start`: up to `;`, or, since a variant may
    omit it, up to the end of the first line (outside brackets) not followed by a `|` line."""
    depth, i = 0, start
    while i < len(src):
        ch = src[i]
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>" and depth:
            depth -= 1
        elif ch == ";" and depth == 0:
            break
        elif ch == "\n" and depth == 0:
            nxt = src[i + 1:].lstrip()
            if not nxt.startswith("|"):
                break
        i += 1
    return src[start:i].strip()


def balanced(src, open_at):
    depth = 0
    for j in range(open_at, len(src)):
        if src[j] in "{(":
            depth += 1
        elif src[j] in "})":
            depth -= 1
            if depth == 0:
                return src[open_at + 1:j]
    raise Skip("unbalanced braces")


def split_top(s, sep, angles=True):
    """Splits s at sep outside brackets; angles=False for expressions, where `<`, `>` and
    `->` are operators, not brackets."""
    out, depth, cur = [], 0, ""
    opens, closes = ("{([<", "})]>") if angles else ("{([", "})]")
    for ch in s:
        if ch in opens:
            depth += 1
        elif ch in closes:
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return out


# ---- values ---------------------------------------------------------------------------------

def render(types, prefix, ty, v):
    kind = ty[0]
    if kind == "int":
        return f"({v})" if isinstance(v, int) and v < 0 else str(v)
    if kind == "tuple":
        return "(" + ", ".join(render(types, prefix, t, x) for t, x in zip(ty[1], v)) + ")"
    _, name, args = ty
    if name == "Int":
        return render(types, prefix, ("int",), v)
    if name == "Bool":
        return "true" if v else "false"
    if name in ("Set", "Seq"):
        items = ", ".join(render(types, prefix, args[0], x) for x in v)
        return ("{" + items + "}") if name == "Set" else ("[" + items + "]")
    if name == "Map":
        return "{" + ", ".join(f"{render(types, prefix, args[0], k)} -> {render(types, prefix, args[1], x)}" for k, x in v) + "}"
    if name == "Option":
        if v == "None":
            return "None"
        return f"Some({render(types, prefix, args[0], v['Some'])})"
    full = types.resolve(prefix, name)
    d = types.defs[full]
    if d[0] == "alias":
        return render(types, d[1], d[2], v)
    if d[0] in ("atoms", "abstract"):
        if ATOMS is None or not isinstance(v, str):
            raise Skip(f"a value of atom type {full}")
        return ATOMS.setdefault((full, v), f"__atom{len(ATOMS)}")
    if d[0] == "struct":
        return f"{full} {{ " + ", ".join(f"{f}: {render(types, p, t, v[f])}" for f, (p, t) in d[2]) + " }"
    if d[0] == "variant":
        if isinstance(v, str):
            return f"{full}::{v}"
        (c, payload), = v.items()
        ck = d[2][c]
        if ck[0] == "tuple":
            xs = payload if len(ck[1]) > 1 else [payload]
            return f"{full}::{c}(" + ", ".join(render(types, p, t, x) for (p, t), x in zip(ck[1], xs)) + ")"
        return f"{full}::{c} {{ " + ", ".join(f"{f}: {render(types, p, t, payload[f])}" for f, (p, t) in ck[1]) + " }"
    raise Skip(f"can't render {full}")


ATOMS = None  # while state_literal renders: {(atom type, atom name): binder}


def state_literal(types, state):
    """The state as a step: a literal, under `any` binders for the atoms it mentions."""
    global ATOMS
    if "State" not in types.defs:
        raise Skip("no State struct")
    ATOMS = {}
    try:
        lit = render(types, "", ("name", "State", []), state)
        atoms = ATOMS
    finally:
        ATOMS = None
    by_type = {}
    for (full, _), b in atoms.items():
        by_type.setdefault(full, []).append(b)
    distinct = [f"require {x} != {y}; " for bs in by_type.values()
                for i, x in enumerate(bs) for y in bs[i + 1:]]
    body = "".join(distinct) + lit
    for (full, _), b in reversed(list(atoms.items())):
        body = f"any {b}: {full} {{ {body} }}"
    return body


# ---- models ---------------------------------------------------------------------------------

DROP = ("init", "invariants", "inductive", "step_properties", "properties", "constraints",
        "step_constraints", "fairness", "symmetry", "view", "refines", "expect", "deadlock",
        "terminal", "hidden")


def model_entries(src, model):
    m = re.search(r"\bmodel\s+" + re.escape(model) + r"\s*\{", src)
    if not m:
        raise Skip(f"no model {model}")
    entries = [e.strip() for e in split_top(balanced(src, m.end() - 1), ";", angles=False)
               if e.strip()]
    if any(e.startswith("spec") for e in entries):
        raise Skip("model with `spec =`")
    return [e for e in entries if e.split("=")[0].strip().split()[0] not in DROP
            or e.startswith("type ")]


def target_of(f):
    """(field of the model to check, predicate name) for a replayable failure, else None."""
    label, kind = f.get("label", ""), f.get("kind")
    m = re.match(r"(?:(\S+) / )?(\S+) evaluation well-defined: (.+)$", label)
    if m:
        # "X evaluation well-defined": X evaluated at the pre-state; "A / X ...": the
        # predicate X evaluated at the state A reaches (an initial state for an init action).
        return ("wd", (m.group(2), m.group(1) is not None))
    if "evaluation well-defined" in label or "choose witness" in label or "refines " in label:
        return None
    if label.endswith("State types"):
        return ("types", None)
    m = re.search(r" (?:preserves|establishes|satisfies) (\S+?)(?:#\d+)?$", label)
    if not m:
        return None
    name = m.group(1)
    if kind in ("step_property",):
        return ("step_properties", name)
    if kind in ("init_property",):
        return None  # temporal initial properties: not replayed
    return ("invariants", name)


def replay(a, spec, model, f, n, outdir):
    tgt = target_of(f)
    if tgt is None:
        return None
    src = open(spec).read()
    types = Types(spec)
    field, name = tgt
    if field == "wd":
        return replay_wd(a, spec, model, f, n, outdir, src, types, name)
    pre, post = f.get("pre"), f.get("post")
    first = pre if pre else post
    if not first:
        return None
    if pre and not post and f.get("kind") not in ("init_type", "init_inductive", "safety_invariant"):
        return None  # a step whose post-state prove couldn't decode: nothing to judge
    lit = state_literal(types, first["state"])
    entries = model_entries(strip_comments(src), model)
    entries.append("init = State::__cti_init")
    entries.append("deadlock = false")
    if field != "types":
        entries.append(f"{field} = [{name}]")
    body = src + f"\nimpl State {{ action __cti_init() -> State {{ {lit} }} }}\n" + \
        "model __cti { " + "; ".join(entries) + "; }\n"
    base = os.path.join(outdir, f"{os.path.basename(spec)[:-6]}_{model}_{n}")
    path = os.path.join(os.path.dirname(spec), f".cti_{os.path.basename(base)}.spock")
    open(path, "w").write(body)
    lines = [{"action": "State::__cti_init", "args": [], "state": first["state"]}]
    if pre and post:
        lines.append({"action": post.get("action"), "args": post.get("args", []), "state": post["state"]})
    tr = base + ".jsonl"
    open(tr, "w").write("".join(json.dumps(x) + "\n" for x in lines))
    try:
        return judge(a, path, tr, base, lines, field, name)
    finally:
        if os.path.exists(path):
            os.remove(path)


EVAL = ("overflow", "division by zero", "no element", "isn't in the map", "out of range",
        "empty", "key twice")


def replay_wd(a, spec, model, f, n, outdir, src, types, name):
    """Replays an evaluation failure of `name` at the CTI's pre-state (or, for "A / X", the
    state A reaches): a step of the action, or the one-state predicate checked as the only
    invariant, must stop on an evaluation error."""
    name, after = name
    pre = f.get("post") if after else f.get("pre")
    if not pre:
        return None
    short = name.split("::")[-1]
    clean = strip_comments(src)
    is_action = re.search(r"\baction\s+" + re.escape(short) + r"\s*\(\s*self\b", clean)
    is_pred = re.search(r"\bfn\s+" + re.escape(short) + r"\s*\(\s*self\s*\)\s*->\s*Bool\b", clean)
    if after:
        is_action = None  # X is evaluated at the state A reaches: a predicate
    if not is_action and not is_pred:
        return None
    lit = state_literal(types, pre["state"])
    entries = model_entries(clean, model)
    entries.append("init = State::__cti_init")
    entries.append("deadlock = false")
    if not is_action:
        entries.append(f"invariants = [{name}]")
    body = src + f"\nimpl State {{ action __cti_init() -> State {{ {lit} }} }}\n" + \
        "model __cti { " + "; ".join(entries) + "; }\n"
    base = os.path.join(outdir, f"{os.path.basename(spec)[:-6]}_{model}_{n}")
    path = os.path.join(os.path.dirname(spec), f".cti_{os.path.basename(base)}.spock")
    open(path, "w").write(body)
    lines = [{"action": "State::__cti_init", "args": [], "state": pre["state"]}]
    if is_action:
        lines.append({"action": name})
    tr = base + ".jsonl"

    def trace():
        open(tr, "w").write("".join(json.dumps(x) + "\n" for x in lines))
        code, out, err = run([a.spock, "trace", path, tr, "--model", "__cti", "--json"], a.timeout * 3)
        try:
            return json.loads(out)["outcome"], out + err
        except Exception:  # noqa: BLE001
            return None, out + err
    try:
        o, text = trace()
        if o and "names no step" in o.get("message", "") and is_action:
            lines[1] = {}  # not a step site: any step of next, which runs the action
            o, text = trace()
        if o is None or (o.get("kind") == "error" and o.get("line") is None):
            shutil.move(path, base + ".spock")
            return ("CTI-REPLAY-ERROR", (o or {}).get("message") or text.strip()[:200], base + ".spock")
        undefined = o.get("kind") == "error" and any(k in o.get("message", "") for k in EVAL)
        if undefined and o.get("line") == len(lines):
            os.remove(path)
            os.remove(tr)
            return ()
        finding = ("CTI-PRE-VIOLATES", o) if o.get("line") == 1 and len(lines) == 2 and \
            o.get("kind") in ("invariant", "error") else ("WD-CTI-NO-ERROR", o)
        shutil.move(path, base + ".spock")
        return finding + (base + ".spock",)
    finally:
        if os.path.exists(path):
            os.remove(path)


def judge(a, path, tr, base, lines, field, name):
    def trace():
        code, out, err = run([a.spock, "trace", path, tr, "--model", "__cti", "--json"], a.timeout * 3)
        try:
            return code, json.loads(out)["outcome"], out + err
        except Exception:  # noqa: BLE001
            return code, None, out + err
    code, o, text = trace()
    if o and "names no step" in o.get("message", "") and len(lines) == 2:
        # prove names the innermost action; spock trace wants a step of `next`: leave it unknown.
        lines[1] = {"action": None, "args": [], "state": lines[1]["state"]}
        open(tr, "w").write("".join(json.dumps(x) + "\n" for x in lines))
        code, o, text = trace()
    if o is None or (o.get("kind") == "error" and o.get("line") is None):
        # spock trace couldn't load the replay copy: a bug of this tool, not of prove
        shutil.move(path, base + ".spock")
        return ("CTI-REPLAY-ERROR", (o or {}).get("message") or text.strip()[:200], base + ".spock")
    want_line = len(lines)
    msg = o.get("message", "") + str(o.get("name", ""))
    is_types = o.get("kind") == "invariant" and (o.get("name") or "").startswith("State.") or \
        "outside its type" in msg
    hit = (o.get("kind") == ("step_property" if field == "step_properties" else "invariant")
           and (field == "types" and is_types or field != "types" and o.get("name") == name)) \
        or (field == "types" and is_types)
    finding = None
    undefined = o.get("kind") == "error" and any(k in o.get("message", "") for k in EVAL)
    if undefined and o.get("line") == want_line and want_line == 2:
        finding = ("CTI-STEP-UNDEFINED", o)
    elif undefined and o.get("line") == 1:
        finding = ("CTI-PRE-UNDEFINED", o)
    elif o.get("kind") == "divergence" or o.get("kind") == "diverges" or code == 14:
        finding = ("CTI-NOT-A-STEP", o)
    elif hit and o.get("line") == want_line:
        finding = None
    elif hit or (o.get("kind") in ("invariant", "error") and o.get("line", want_line) < want_line):
        finding = ("CTI-PRE-VIOLATES", o)
    else:
        finding = ("CTI-NO-VIOLATION", o)
    if finding:
        shutil.move(path, base + ".spock")
        return finding + (base + ".spock",)
    os.remove(path)
    os.remove(tr)
    return ()


def specs_in(paths):
    for p in paths:
        if os.path.isdir(p):
            for root, _, files in os.walk(p):
                for fn in sorted(files):
                    if fn.endswith(".spock") and not fn.startswith(".cti_"):
                        yield os.path.join(root, fn)
        else:
            yield p


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--model", default=None)
    ap.add_argument("--timeout", type=int, default=10)
    add_common_args(ap, "cti_replay")
    a = ap.parse_args()
    isolate_cache()
    outdir = out_dir("cti_replay", a.out)
    tally = {"replayed": 0, "skipped": 0, "findings": 0}
    for spec in specs_in(a.paths):
        models = [a.model] if a.model else re.findall(r"^\s*model\s+(\w+)", open(spec).read(), re.M)
        for model in models:
            code, out, err = run([a.spock, "prove", spec, "--model", model, "--json",
                                  "--timeout", str(a.timeout), "--workers", "1"] + no_triage(a.spock),
                                 a.timeout * 30)
            try:
                fails = json.loads(out).get("failures") or []
            except Exception:  # noqa: BLE001
                continue
            for n, f in enumerate(fails):
                try:
                    r = replay(a, spec, model, f, n, outdir)
                except Skip as e:
                    tally["skipped"] += 1
                    continue
                if r is None:
                    tally["skipped"] += 1
                    continue
                tally["replayed"] += 1
                if r:
                    tally["findings"] += 1
                    sev = {"CTI-STEP-UNDEFINED": "P3", "CTI-PRE-UNDEFINED": "P3",
                           "CTI-REPLAY-ERROR": "TOOL"}.get(r[0], "P2")
                    print(f"{sev} {r[0]}: {spec} --model {model}: {f['label']}: "
                          f"{json.dumps(r[1])[:200]} ({r[2]})", flush=True)
    print(json.dumps(tally))


if __name__ == "__main__":
    main()
