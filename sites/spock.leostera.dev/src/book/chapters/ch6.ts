import type { Chapter } from '../types.ts';

const EVENS_SPEC = `// A counter that climbs by two. It never lands on 7, but why?

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        Self { ..self, x: self.x + 2 }
    }

    fn never_seven(self) -> Bool {
        self.x != 7
    }

    fn even(self) -> Bool {
        self.x % 2 == 0
    }

    fn small(self) -> Bool {
        self.x <= 20
    }
}

model ten_steps {
    init = State::init;
    next = State::next;
    invariants = [State::never_seven];
    constraints = [State::small];
    deadlock = false;
}

model forever {
    init = State::init;
    next = State::next;
    invariants = [State::never_seven];
    deadlock = false;
}

model forever_even {
    ..forever;
    inductive = [State::even];
}`;

export const ch6: Chapter = {
  number: 6,
  slug: '6-climbing-past-infinity',
  title: 'Climbing Past Infinity',
  subtitle: 'induction, inductive invariants, CTIs, and triage',
  summary:
    'Step off the finite map: learn why true invariants can still fail induction, how to read a Counterexample to Induction (CTI), and how to tell a weak invariant from a real bug.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Picture a ladder whose rungs are numbered with `Int`:',
        '`init` starts at `x = 0`. Each step of `next` climbs by two: `x + 2`.',
        'Does this ladder ever land on `7`?',
      ],
      qCode: {
        look: 'editor',
        text: `struct State { x: Int }

impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { Self { ..self, x: self.x + 2 } }
    fn never_seven(self) -> Bool { self.x != 7 }
}`,
      },
      a: ['No!', 'It visits `0, 2, 4, 6, 8, ...` and skips right past `7` forever.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Can breadth-first search prove `self.x != 7` for **every** rung of that infinite ladder?'],
      a: [
        'No!',
        'BFS can check `x <= 20` (11 states) or `x <= 1,000,000`, and it is wonderful for finding bugs fast. But it can never finish counting to infinity — nor can it check every number of servers `N = 1, 2, 3, ...` one by one.',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Then how can we be 100% sure a property `Ind` holds on **every** reachable state — even when there are infinitely many?',
      ],
      a: [
        'With **mathematical induction** — three checks (plus well-definedness `wd` on every expression):',
        '1. **Initiation:** every `init` state satisfies `Ind`.',
        '2. **Consecution:** from *any* state `s` satisfying `Ind`, every `next` step lands in a state `s\'` that still satisfies `Ind`.',
        '3. **Safety:** every state satisfying `Ind` also satisfies our target `invariant`.',
        'Notice that none of those three checks ever unrolls a long trace — consecution only ever looks at **one single step** `s → s\'`!',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Let’s try induction by hand with `Ind = never_seven` (`self.x != 7`).',
        'Check #1 (Initiation): does `x = 0` satisfy `x != 7`?',
      ],
      a: ['Yes,', '`0 != 7` is true.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'Now check #2 (Consecution): pick **any** integer `x` such that `x != 7`.',
        'Must `x + 2 != 7` also be true?',
      ],
      a: [
        'NO!',
        'What if `x = 5`?! `5 != 7` is true — yet one step of `next` gives `5 + 2 = 7`, which breaks `never_seven`!',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Wait a minute! Can our ladder *ever* reach `x = 5`?'],
      a: [
        'No — `5` is **unreachable**!',
        'Yet consecution only knew `x != 7`, and `x != 7` forgot to rule out `5`. That two-state witness (`pre-state: x = 5`, `step: next -> x = 7`) is called a **Counterexample to Induction (CTI)**.',
        'A property can be 100% true on every reachable state and *still* fail induction because it is too weak to explain *why* unreachable bad pre-states cannot happen.',
      ],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'What stronger fact about `x` rules out `5` — and survives `+ 2` forever?',
      ],
      a: [
        '`fn even(self) -> Bool { self.x % 2 == 0 }`!',
        'Test all three checks by hand:',
        '1. **Initiation:** `0 % 2 == 0` — true!',
        '2. **Consecution:** if `x % 2 == 0`, then `(x + 2) % 2 == 0` — true for *every* integer `x`!',
        '3. **Safety:** if `x % 2 == 0`, then `x != 7` — true!',
        'We call `even` an **inductive invariant**. In three tiny steps, you just proved `never_seven` across infinity!',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'Now imagine you are working on a real protocol — not a tiny ladder — and an automated prover hands you a CTI (`pre-state → step → broken post-state`).',
        'There are always **two** very different reasons a CTI can appear. What are they?',
      ],
      a: [
        '1. **A real bug:** the pre-state *is* reachable from `init` — your protocol genuinely breaks!',
        '2. **A too-weak inductive invariant:** the pre-state is *unreachable* — your protocol may be fine, you just need to add a conjunct to `inductive` explaining why that pre-state is impossible.',
        'Separating (1) from (2) is called **CTI triage** — and as we are about to see in Chapter 7, Spock does it automatically!',
      ],
    },
    {
      kind: 'interlude',
      heading: 'Take a deep breath.',
      note: 'You now know the entire mental model of Typed TLA: states, actions, behaviors, invariants, well-definedness, stuttering, fairness, and induction. Time to meet the machine that checks it all for you.',
      reserve: 'This space reserved for Plomeek soup stains.',
    },
    {
      kind: 'law',
      title: 'The Law of Induction',
      body: [
        'A true invariant can still fail induction if it forgets why unreachable pre-states cannot exist.',
        'Whenever you see a CTI, ask one question first: can this pre-state be reached from `init`? If yes, fix the protocol; if no, teach `inductive` why.',
      ],
    },
  ],
  files: [{ filename: 'evens.spock', content: EVENS_SPEC }],
  checks: [
    {
      command: 'check',
      specFile: 'evens.spock',
      model: 'ten_steps',
      expectExit: 0,
      expectContains: ['ten_steps: ok, 11 distinct states, depth 11 (12 generated'],
    },
    {
      command: 'prove',
      specFile: 'evens.spock',
      model: 'forever',
      expectExit: 12,
      expectContains: [
        "State::next doesn't preserve State::never_seven",
        'x = 5',
        'x = 7',
        'triage: pre-state is unreachable within 6 steps',
      ],
    },
    {
      command: 'prove',
      specFile: 'evens.spock',
      model: 'forever_even',
      expectExit: 0,
      expectContains: ['forever_even: proved 7/7 obligations'],
    },
  ],
};
