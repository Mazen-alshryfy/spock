import type { Chapter } from '../types.ts';

const LOCK_TRACE_SPEC = `// The atomic lock we will check real execution logs against.

type Proc;

type Pc = | Idle | Waiting | Critical

struct State {
    pc: Map<Proc, Pc>,
    locked: Bool,
}

impl State {
    action init() -> State {
        State { pc: { p -> Idle for p: Proc }, locked: false }
    }

    action want(self, p: Proc) -> State {
        require self.pc[p] == Idle;
        Self { ..self, pc: self.pc.update(p, Waiting) }
    }

    action enter(self, p: Proc) -> State {
        require self.pc[p] == Waiting && !self.locked;
        Self { ..self, pc: self.pc.update(p, Critical), locked: true }
    }

    action leave(self, p: Proc) -> State {
        require self.pc[p] == Critical;
        Self { ..self, pc: self.pc.update(p, Idle), locked: false }
    }

    action next(self) -> State {
        any p: Proc { any { self.want(p), self.enter(p), self.leave(p) } }
    }

    fn mutual_exclusion(self) -> Bool {
        all p: Proc, q: Proc {
            self.pc[p] == Critical && self.pc[q] == Critical ==> p == q
        }
    }
}

model two {
    type Proc = {p1, p2};
    init = State::init;
    next = State::next;
    invariants = [State::mutual_exclusion];
}`;

const GOOD_TRACE = `{"state":{"locked":false}}
{"action":"want","args":["p1"],"state":{"pc[p1]":"Waiting"}}
{"action":"enter","args":["p1"],"state":{"locked":true}}`;

const FULL_TRACE = `{"state":{"locked":false}}
{"action":"want","args":["p1"],"state":{"pc[p1]":"Waiting"}}
{"action":"enter","args":["p1"],"state":{"locked":true}}
{"action":"leave","args":["p1"],"state":{"locked":false}}`;

const BAD_TRACE = `{"state":{"locked":false}}
{"action":"want","args":["p1"],"state":{"pc[p1]":"Waiting"}}
{"action":"want","args":["p2"],"state":{"pc[p2]":"Waiting"}}
{"action":"enter","args":["p1"],"state":{"locked":true}}
{"action":"enter","args":["p2"],"state":{"locked":true}}`;

export const ch8: Chapter = {
  number: 8,
  slug: '8-when-the-rubber-meets-the-spec',
  title: 'When the Rubber Meets the Spec',
  subtitle: 'trace conformance, coverage gates, observability hooks, and fail-fast values',
  summary:
    'Close the loop between design and production code: replay NDJSON traces with spock trace, enforce coverage gates, hook into tracing/OTel/Vitest without runtime bloat, and understand why NaN and null must fail fast.',
  epigraph: {
    quote: 'Speculation is unnecessary when the facts contradict the model.',
    by: 'Spock',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'You checked your spec with `spock check` and proved it for all `N` with `spock prove`. Six months later, someone refactors the Rust or TypeScript implementation.',
        'How do we know the *real running code* still obeys our `.spock` file?',
      ],
      choices: [
        {
          label: 'Emit a line of NDJSON on each step of a real test run and validate it against the exact same `.spock` file with `spock trace`!',
          correct: true,
        },
        {
          label: 'Re-run `spock prove` — it inspects the Rust and TypeScript code automatically.',
          hint: '`spock prove` checks your *specification*, not your application source code! To connect code to spec, we feed real execution traces into `spock trace`.',
        },
        {
          label: 'Keep a comment in `README.md` reminding people to update the spec.',
          hint: 'Comments rot by Tuesday! Automated trace conformance runs right inside `cargo test` and `vitest` on every commit.',
        },
      ],
      a: [
        '**By checking real execution traces against the exact same `.spock` file!**',
        'Each line of NDJSON names the action (optional), its arguments (optional), and whatever slice of state your code can observe right after the step — logged while holding the lock that makes the step atomic.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'Look at `good.jsonl` below. Line 1 only logs `{"locked":false}` — it never mentions `pc`! Line 2 only logs `pc[p1]` — it never mentions `pc[p2]` or `locked`!',
        'Does `spock trace` reject `good.jsonl` for leaving fields out?',
      ],
      qCode: {
        look: 'editor',
        title: 'good.jsonl',
        text: GOOD_TRACE,
      },
      choices: [
        {
          label: 'No! Omitted fields are wildcards: Spock tracks the **frontier** of all spec states consistent with what was logged, and map paths like `"pc[p1]"` match just that single entry.',
          correct: true,
        },
        {
          label: 'Yes — every trace line must serialize the entire global state of every node.',
          hint: 'Real distributed services rarely have a god’s-eye view of every node! Spock’s frontier simulator lets each line log only what the local process can actually observe.',
        },
        {
          label: 'No, because `spock trace` ignores the `state` field completely.',
          hint: 'Oh, it definitely checks every logged field! If `"locked": true` appeared when the spec says `false`, `spock trace` rejects that line immediately.',
        },
      ],
      a: [
        '**No — partial observation is a first-class feature!**',
        'Spock simulates a **frontier** of candidate spec states. At line 1 it keeps every initial state where `locked == false`. At line 2 it advances every candidate through `State::want(p1)` and filters to those where `pc[p1] == Waiting`. (And if a line omits `"action"`, Spock allows *any* action — or a stuttering step! Unlogged internal steps like dropped packets can even be declared in `hidden = [State::lose];`.)',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock trace lock_trace.spock good.jsonl',
        text: `$ spock trace lock_trace.spock good.jsonl --model two
two: ok, a behavior matches all 3 states of good.jsonl (at most 1 candidate state, 5 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Now suppose a buggy implementation lets `p2` enter the critical section while `p1` still holds the lock (`bad.jsonl`, line 5).',
        'What does `spock trace` report?',
      ],
      qCode: {
        look: 'editor',
        title: 'bad.jsonl',
        text: BAD_TRACE,
      },
      choices: [
        {
          label: 'Exit 14 — it pinpoints **line 5**, explains `the spec\'s State::enter(p2) isn\'t enabled`, and prints the exact spec state reconstructed up through line 4!',
          correct: true,
        },
        {
          label: 'Exit 0, because `p2` was in `Waiting` so `enter(p2)` looked plausible.',
          hint: 'At line 4, `p1` set `locked = true`! So on line 5, `enter(p2)`’s guard `!self.locked` is `false` — no spec behavior can take that step!',
        },
        {
          label: 'Exit 12, because `bad.jsonl` violates `mutual_exclusion` on line 1.',
          hint: 'Lines 1–4 are all legal! The divergence happens on line 5 when the implementation takes a transition the spec forbids (exit 14).',
        },
      ],
      a: [
        '**Exit 14 — pointing straight at line 5 and the exact disabled action!**',
        'And notice: `spock trace` *also* checks your model’s range bounds, `invariants`, and `step_properties` on every state along the matched path (exiting 12 or 13 if any breaks).',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock trace lock_trace.spock bad.jsonl',
        text: `$ spock trace lock_trace.spock bad.jsonl --model two
error: no behavior of two matches line 5 of bad.jsonl
 --> bad.jsonl:5:1
  |
5 | {"action":"enter","args":["p2"],"state":{"locked":true}}
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
the spec's State::enter(p2) isn't enabled
a behavior that matches lines 1 to 4, 4 states:
  1  State::init  // line 1
       pc = {p1 -> Idle, p2 -> Idle}
       locked = false
  2  State::want(p1)  // line 2
       pc[p1] = Waiting
  3  State::want(p2)  // line 3
       pc[p2] = Waiting
  4  State::enter(p1)  // line 4
       pc[p1] = Critical
       locked = true`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Hold on — let’s think like a skeptical adversary for a moment!',
        'Our `good.jsonl` earlier passed with exit `0`, even though `p1` *never* called `leave(p1)`. What if a test accidentally emits only line 1 (or forgets to exercise half the actions)?',
        'How do we stop an under-exercised trace from giving us a false sense of security?',
      ],
      choices: [
        {
          label: 'Turn on **coverage gates** like `--require-all-actions` (and `--require-all-fields`, `--max-stutters`), which fail with exit 16 if any action was never exercised!',
          correct: true,
        },
        {
          label: 'Require every trace to have at least 10,000 lines.',
          hint: 'Ten thousand copies of `want` still never test `leave`! Action and field coverage gates check *what* was exercised, not just length.',
        },
        {
          label: 'You can’t — trace checking can never know which actions exist in the spec.',
          hint: 'Spock already compiled the spec! It knows every action and every state field, and checks coverage right out of the box.',
        },
      ],
      a: [
        '**Coverage gates (`--require-all-actions`, `--require-all-fields`, `--max-stutters`)!**',
        'Run `good.jsonl` with `--require-all-actions` and Spock catches the gap immediately (`exit 16: missing State::leave`). Add the `leave(p1)` line (`full.jsonl`), and all 3/3 actions pass:',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock trace --require-all-actions',
        text: `$ spock trace lock_trace.spock good.jsonl --model two --require-all-actions
two: ok, a behavior matches all 3 states of good.jsonl (at most 1 candidate state, 5 generated in 0.00 s) 🖖
error: trace coverage failed:
  actions covered 2/3: missing State::leave

$ spock trace lock_trace.spock full.jsonl --model two --require-all-actions
two: ok, a behavior matches all 4 states of full.jsonl (at most 1 candidate state, 7 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'Now for a subtle, wicked JavaScript/JSON trap that bit real systems in our adversarial audits!',
        'Suppose a TypeScript test computes `const count = 0 / 0;` (`NaN`) or reads a typo’d property `obj.loked` (`undefined`) and passes `{ count, locked: obj.loked }` into a trace.',
        'What would plain `JSON.stringify` silently do if we didn’t stop it first?',
      ],
      choices: [
        {
          label: '`JSON.stringify` silently turns `NaN`/`Infinity` into `null` and silently *drops* `undefined` keys — turning broken runtime values into wildcards that could falsely pass!',
          correct: true,
        },
        {
          label: '`JSON.stringify` throws a `TypeError` on `NaN` and `undefined` automatically.',
          hint: 'If only! In JavaScript, `JSON.stringify({ a: NaN, b: undefined })` happily returns `"{\\"a\\":null}"` with zero errors!',
        },
        {
          label: '`JSON.stringify` encodes `NaN` as `"NaN"`, which Spock parses as `0`.',
          hint: 'Neither! `JSON.stringify` turns `NaN` and `±Infinity` into `null` and erases `undefined` fields entirely.',
        },
      ],
      a: [
        '**`JSON.stringify` silently launders `NaN` into `null` and erases `undefined` keys!**',
        'If a trace checker treated `null` or missing keys carelessly, a broken `NaN` field could masquerade as *"not observed"* and make a failing test turn green! That is why **`vitest-spock` fails fast** on `NaN`, `±Infinity`, and `undefined` *before* serialization, and **`spock trace` rejects JSON `null`** on any non-`Option` state field (`null` means `None` only for `Option<T>`).',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'One last question! Do you have to scatter `spock_trace` imports throughout your production Rust or TypeScript code to emit traces?',
      ],
      choices: [
        {
          label: 'No! Production code only emits ordinary `tracing` events, `log` records, `console` JSON, or OpenTelemetry spans — tests attach `spock_trace::tracing::capture()` or `vitest-spock` as dev-only hooks with **zero** production runtime dependency.',
          correct: true,
        },
        {
          label: 'Yes — your production binary has to link Cranelift and Z3.',
          hint: 'Never! Production code stays lean: `spock_trace` and `vitest-spock` live strictly in `[dev-dependencies]` / `devDependencies`.',
        },
        {
          label: 'Yes — you must rewrite your server in Spock.',
          hint: 'Spock specifies and verifies your design, and checks your existing Rust, TypeScript, or Cloudflare Workers implementation via traces!',
        },
      ],
      a: [
        '**Zero production runtime dependency!**',
        'In Rust, emit ordinary `tracing::info!(target: "spock", ...)` events in production and capture them in `cargo test` with `spock_trace::tracing::capture()`. In TypeScript / Cloudflare Workers, use `vitest-spock` (`createTrace`, `captureConsole`, `createOtelSpanProcessor`, or Durable Object service bindings) and `await expect(trace).toConformTo("specs/lock.spock", { model: "two", requireAllActions: true })`.',
      ],
      aCode: {
        look: 'editor',
        title: 'zero-instrumentation tests (Rust & Vitest)',
        text: `// Rust cargo test (spock_trace = { version = "0.10", features = ["tracing"] })
let run = spock_trace::tracing::capture();
exercise_lock_scenario();
run.check("specs/lock.spock", Some("two")).unwrap();

// TypeScript / Vitest (vitest-spock)
const trace = createTrace({ locked: false });
trace.step("want", ["p1"], { "pc[p1]": "Waiting" });
trace.step("enter", ["p1"], { locked: true });
trace.step("leave", ["p1"], { locked: false });
await expect(trace).toConformTo("specs/lock.spock", {
  model: "two",
  requireAllActions: true,
});`,
      },
    },
    {
      kind: 'law',
      title: 'The Last Law — The Law of Reality',
      body: [
        'A model that never meets your code is a bedtime story.',
        'Replay real traces against the spec in CI, enforce action and field coverage so silence cannot pass, and fail fast on `NaN`, `undefined`, and stray `null` so a broken value can never hide behind a wildcard.',
      ],
    },
    {
      kind: 'interlude',
      heading: 'You made it to the end of The Little Checker!',
      note: 'From a single desk lamp to Two-Phase Commit proved for all N and checked against live code — one tiny question at a time. Now go write a `.spock` file for the trickiest state machine in your codebase, break a guard on purpose, and have another biscuit.',
      reserve: 'Live long, and check every world. 🖖',
    },
  ],
  files: [
    { filename: 'lock_trace.spock', content: LOCK_TRACE_SPEC },
    { filename: 'good.jsonl', content: GOOD_TRACE },
    { filename: 'full.jsonl', content: FULL_TRACE },
    { filename: 'bad.jsonl', content: BAD_TRACE },
  ],
  checks: [
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'good.jsonl',
      model: 'two',
      expectExit: 0,
      expectContains: ['two: ok, a behavior matches all 3 states of good.jsonl'],
    },
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'good.jsonl',
      model: 'two',
      extraArgs: ['--require-all-actions'],
      expectExit: 16,
      expectContains: ['trace coverage failed:', 'missing State::leave'],
    },
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'full.jsonl',
      model: 'two',
      extraArgs: ['--require-all-actions'],
      expectExit: 0,
      expectContains: ['two: ok, a behavior matches all 4 states of full.jsonl'],
    },
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'bad.jsonl',
      model: 'two',
      expectExit: 14,
      expectContains: [
        'no behavior of two matches line 5 of bad.jsonl',
        "State::enter(p2) isn't enabled",
      ],
    },
  ],
};
