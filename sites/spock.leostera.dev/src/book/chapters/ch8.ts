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
  subtitle: 'trace conformance, partial observation, coverage gates, fail-fast values, and hooks',
  summary:
    'Tie specifications back to real Rust and TypeScript code: NDJSON traces, frontier simulation, coverage gates, rejecting NaN/null fast, and zero-instrumentation test hooks.',
  blocks: [
    // --- Part 1: Traces & Partial Observation ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['Your specification passed `spock check` and `spock prove`. Months later, someone refactors the Rust or TypeScript implementation. Does `spock prove` know whether the code still matches the spec?'],
      a: [
        'No,',
        '`spock prove` verified the design, not the application code. To keep code and spec connected, we record a trace of the real program’s steps and check it with `spock trace`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['What does one line of a trace look like?'],
      a: [
        'One line of JSON (NDJSON): line 1 gives the initial state, and each later line names the action, its arguments, and whatever slice of state the code can observe right after the step — logged while holding the lock that makes the step atomic:',
      ],
      aCode: {
        look: 'editor',
        text: GOOD_TRACE,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Look at line 1 of `good.jsonl`: `{"state":{"locked":false}}`. It never mentions `pc`! Does `spock trace` reject it for leaving `pc` out?'],
      a: [
        'No,',
        'omitted fields act as wildcards. Real distributed processes rarely see the whole global state at once.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Look at line 2: `"pc[p1]": "Waiting"`. Do you have to log the entire `pc` map just to check one process?'],
      a: [
        'No,',
        'a map path like `"pc[p1]"` constrains just that single entry while leaving every other key open.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['How does `spock trace` check a trace when some fields are omitted?'],
      a: [
        'It tracks the **frontier** of all spec states consistent with the lines seen so far, advancing every candidate through the logged action (and also allowing stuttering when `"action"` is omitted, or unlogged internal steps listed in `hidden = [...]`):',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock good.jsonl --model two
two: ok, a behavior matches all 3 states of good.jsonl (at most 1 candidate state, 5 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'rule',
      title: 'The Rule of Partial Traces',
      body: [
        'Log only what the code can genuinely observe while holding its lock; frontier simulation fills in every consistent hidden state.',
      ],
    },

    // --- Part 2: Catching Real Code Divergences ---
    {
      kind: 'qa',
      id: 'f6',
      q: ['Suppose a buggy implementation lets `p2` enter the critical section on line 5 while `p1` still holds the lock (`bad.jsonl`). What happens?'],
      qCode: {
        look: 'editor',
        text: BAD_TRACE,
      },
      a: [
        'The frontier becomes empty on line 5! `spock trace` exits `14`, points straight at line 5, explains `the spec\'s State::enter(p2) isn\'t enabled`, and prints the exact spec state reconstructed up through line 4:',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock bad.jsonl --model two
error: no behavior of two matches line 5 of bad.jsonl
the spec's State::enter(p2) isn't enabled`,
      },
    },

    // --- Part 3: Coverage Gates ---
    {
      kind: 'qa',
      id: 'f7',
      q: ['Look back at `good.jsonl`: it passed with exit `0`, even though `p1` never called `leave(p1)`. Could an almost-empty test trace falsely look green?'],
      a: ['Yes,', 'a trace that only logs `init` conforms trivially without exercising any actions at all.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['How do we force CI to verify that our tests actually exercised every action in the spec?'],
      a: [
        'Pass `--require-all-actions` (and `--require-all-fields` or `--max-stutters`). On `good.jsonl`, Spock exits `16` (`missing State::leave`); add `leave(p1)` (`full.jsonl`) and all `3/3` actions pass:',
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
      kind: 'rule',
      title: 'The Rule of Coverage',
      body: [
        'Silence must never pass: pair trace conformance with `--require-all-actions` and `--require-all-fields` so under-exercised tests fail loudly.',
      ],
    },

    // --- Part 4: Fail-Fast Values ---
    {
      kind: 'qa',
      id: 'f9',
      q: ['In JavaScript, what does `JSON.stringify({ count: NaN, locked: undefined })` silently return?'],
      a: [
        '`"{\\"count\\":null}"` — it turns `NaN` (and `±Infinity`) into `null`, and quietly deletes the `undefined` key!',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Why would that be dangerous in a trace checker?'],
      a: [
        'Because if `null` or a dropped key were silently treated as *"unobserved"*, a broken `NaN` or typo’d `undefined` field in your code would turn into a wildcard and make a failing test pass!',
        'That is why `vitest-spock` rejects `NaN`, `±Infinity`, and `undefined` *before* serialization, and `spock trace` rejects JSON `null` on any non-`Option` state field.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Fail-Fast Values',
      body: [
        'A broken runtime value (`NaN`, `±Infinity`, `undefined`, or stray `null`) must fail immediately — never silently degrade into a wildcard.',
      ],
    },

    // --- Part 5: Zero-Instrumentation Hooks ---
    {
      kind: 'qa',
      id: 'f11',
      q: ['Do you have to link `spock_trace` or Cranelift into your production binary to collect traces?'],
      a: [
        'No — zero production runtime dependency.',
        'Production code emits ordinary `tracing` events, `log` records, `console` JSON, or OpenTelemetry spans; your tests attach `spock_trace::tracing::capture()` (Rust) or `vitest-spock` (TypeScript / Cloudflare Workers) as dev-only hooks:',
      ],
      aCode: {
        look: 'editor',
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
        'A specification that never meets your code is a bedtime story.',
        'Replay real traces against your spec in CI so design and implementation stay honest together.',
      ],
    },
    {
      kind: 'interlude',
      heading: 'You made it to the end of The Little Checker.',
      note: 'Now go read a spec with clear eyes, help your agents write sharper ones, break a guard on purpose — and have another biscuit.',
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
