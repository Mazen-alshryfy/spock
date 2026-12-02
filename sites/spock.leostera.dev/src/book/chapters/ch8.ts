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
    'Keep real Rust and TypeScript code honest against the spec: replay NDJSON traces with spock trace, enforce coverage gates, attach dev-only observability hooks, and reject NaN/null fast.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Your spec passed `spock check` and `spock prove`. Months later, someone refactors the Rust or TypeScript code.',
        'How do we know the real implementation still obeys the `.spock` file?',
      ],
      a: [
        'Emit a line of NDJSON on each step of a test run and check it against the exact same `.spock` file with `spock trace`!',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'Look at `good.jsonl`. Line 1 only logs `{"locked":false}` — it leaves out `pc`! Line 2 only logs `"pc[p1]": "Waiting"`.',
        'Is that allowed?',
      ],
      qCode: {
        look: 'editor',
        text: GOOD_TRACE,
      },
      a: [
        'Yes! Partial observation is built in.',
        'Omitted fields act as wildcards, and `spock trace` tracks the **frontier** of all spec states consistent with what was logged:',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock good.jsonl --model two
two: ok, a behavior matches all 3 states of good.jsonl (at most 1 candidate state, 5 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Now suppose a buggy lock lets `p2` enter while `p1` still holds the lock (`bad.jsonl`, line 5). What does `spock trace` say?',
      ],
      qCode: {
        look: 'editor',
        text: BAD_TRACE,
      },
      a: [
        'Exit 14 — pointing straight at line 5 (`the spec\'s State::enter(p2) isn\'t enabled`) and printing the reconstructed spec state up through line 4:',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock bad.jsonl --model two
error: no behavior of two matches line 5 of bad.jsonl
the spec's State::enter(p2) isn't enabled`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Notice `good.jsonl` passed even though `p1` never called `leave(p1)`.',
        'How do we stop an under-exercised test trace from silently passing?',
      ],
      a: [
        'Pass `--require-all-actions` (and `--require-all-fields`, `--max-stutters`).',
        'On `good.jsonl`, Spock exits 16 (`actions covered 2/3: missing State::leave`). Add `leave(p1)` (`full.jsonl`) and all 3/3 actions pass!',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock good.jsonl --model two --require-all-actions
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
        'Why must `NaN`, `±Infinity`, `undefined`, and stray JSON `null` fail fast in trace validation?',
      ],
      a: [
        'Because in JavaScript, `JSON.stringify` silently turns `NaN` into `null` and silently drops `undefined` keys — turning broken runtime values into wildcards that could falsely pass!',
        'That is why `vitest-spock` rejects `NaN`, `±Infinity`, and `undefined` before serialization, and `spock trace` rejects `null` on any non-`Option` state field.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Do you need to link `spock_trace` into your production binary to record traces?',
      ],
      a: [
        'No — zero production runtime dependency!',
        'Production code emits ordinary `tracing` events, `log` records, `console` JSON, or OpenTelemetry spans; tests attach `spock_trace::tracing::capture()` or `vitest-spock` as dev-only hooks.',
      ],
      aCode: {
        look: 'editor',
        text: `// Rust cargo test (dev-dependency: spock_trace = { version = "0.10", features = ["tracing"] })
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
        'Replay real traces against the spec in CI, enforce coverage gates so silence cannot pass, and fail fast on `NaN`, `undefined`, and stray `null` so a broken value can never hide behind a wildcard.',
      ],
    },
    {
      kind: 'interlude',
      heading: 'You made it to the end of The Little Checker.',
      note: 'Now go read a spec with clear eyes, help your agents write a sharper one, break a guard on purpose — and have another biscuit.',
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
