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
  subtitle: 'infinite worlds, mathematical induction, inductive invariants, CTIs, and triage',
  summary:
    'Step off the finite map: learn initiation, consecution, safety, why true invariants fail induction, how to read a Counterexample to Induction (CTI), and how triage separates real bugs from missing facts.',
  blocks: [
    // --- Part 1: Infinite Worlds ---
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Picture a ladder whose rung is an unbounded `x: Int`. It starts at `x = 0`, and each step climbs by two: `Self { ..self, x: self.x + 2 }`.',
        'What are the first five states this ladder reaches?',
      ],
      a: ['`0 → 2 → 4 → 6 → 8`.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Does this ladder ever reach `7`?'],
      a: ['No,', 'every rung it visits is even, and `7` is odd.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Does it ever stop finding new states?'],
      a: ['No,', '`10, 12, 14, ...` continues forever.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Can breadth-first search explore every reachable rung of this ladder?'],
      a: [
        'No,',
        'BFS can only finish on a **finite** slice — for instance by adding a constraint `self.x <= 20` (`11` distinct states). It can never finish counting to infinity, nor can it check every cluster size `N = 1, 2, 3, ...` one by one.',
      ],
    },

    // --- Part 2: Induction (Initiation, Consecution, Safety) ---
    {
      kind: 'qa',
      id: 'f5',
      q: ['Then how can we prove a property `Ind` holds on **every** reachable state without enumerating them all?'],
      a: [
        'By **induction** — three finite checks (plus well-definedness `wd` on every expression):',
        '1. **Initiation:** every initial state satisfies `Ind`.',
        '2. **Consecution:** from *any* state `s` satisfying `Ind`, every `next` step lands in a state `s\'` that still satisfies `Ind`.',
        '3. **Safety:** every state satisfying `Ind` also satisfies our target `invariant`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['In the consecution check, does the prover remember all the steps taken since `init`?'],
      a: [
        'No,',
        'consecution looks at **one single step** `s → s\'`, starting from *any* state `s` in the entire universe where `Ind(s)` is `true`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Induction',
      body: [
        'If `Ind` holds on every initial state, and every `next` step preserves `Ind`, then `Ind` holds on every reachable state — even across infinity.',
      ],
    },

    // --- Part 3: Trying Ind = (x != 7) and Meeting a CTI ---
    {
      kind: 'qa',
      id: 'f7',
      q: ['Can we prove `never_seven` (`self.x != 7`) using `Ind = (self.x != 7)` itself? First check initiation: does `x = 0` satisfy `x != 7`?'],
      a: ['Yes,', '`0 != 7` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Now test consecution on a few values! If `x = 0`, does `x != 7` hold, and does `x + 2 != 7` hold?'],
      a: ['Yes,', '`0 != 7` and `2 != 7`.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['If `x = 4`, does `x != 7` hold, and does `x + 2 != 7` hold?'],
      a: ['Yes,', '`4 != 7` and `6 != 7`.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Now try `x = 5`. Does `x = 5` satisfy `x != 7`?'],
      a: ['Yes,', '`5 != 7` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['Take one `next` step from `x = 5`. Does `x + 2 != 7` still hold?'],
      a: [
        'No,',
        '`5 + 2` is `7`, which breaks `never_seven`! Consecution **fails** at `x = 5 → x = 7`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['What do we call that two-state witness (`pre-state: x = 5`, `step: next`, `post-state: x = 7`)?'],
      a: [
        'A **Counterexample to Induction (CTI)**.',
        'It is a state where `Ind` holds, followed by a single legal step that breaks `Ind`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['Wait — can our ladder ever actually reach `x = 5` starting from `x = 0`?'],
      a: [
        'No,',
        '`x = 5` is **unreachable**! Yet `x != 7` failed induction anyway because `x != 7` forgot to rule out `5`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of CTIs',
      body: [
        'A property can be true on every reachable state and still fail induction if it allows an unreachable pre-state to step into a bad state.',
      ],
    },

    // --- Part 4: Strengthening the Inductive Invariant ---
    {
      kind: 'qa',
      id: 'f14',
      q: ['What if we try strengthening `Ind` to `self.x >= 0 && self.x != 7`? Does that rule out `x = 5`?'],
      a: ['No,', '`5 >= 0 && 5 != 7` is still `true`, so `5 → 7` is still a CTI.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['What property of `x` *does* rule out `x = 5`?'],
      a: ['Being **even**: `fn even(self) -> Bool { self.x % 2 == 0 }`.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Check initiation for `even`: does `x = 0` satisfy `0 % 2 == 0`?'],
      a: ['Yes,', '`0` is even.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Check consecution for `even`: if *any* integer `x` satisfies `x % 2 == 0`, must `(x + 2) % 2 == 0` hold?'],
      a: ['Yes,', 'adding `2` to any even integer always produces an even integer.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Check safety: if `x % 2 == 0`, must `x != 7` hold?'],
      a: ['Yes,', 'because `7 % 2` is `1`, not `0`.'],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['And check well-definedness: is `self.x % 2` always well-defined?'],
      a: [
        'Yes,',
        'because the divisor `2` is never `0`. Every piece of the proof holds — we just proved `self.x != 7` for **every** step to infinity!',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Strengthening',
      body: [
        'When a CTI’s pre-state is unreachable, add a fact to `inductive` that rules that pre-state out and is itself preserved by every step.',
      ],
    },

    // --- Part 5: CTI Triage ---
    {
      kind: 'qa',
      id: 'f20',
      q: ['When an inductive proof hands you a CTI (`pre-state → step → bad post-state`), what are the only two things it can mean?'],
      a: [
        '1. The pre-state is **reachable** from `init` — meaning you found a **real bug** in the protocol.',
        '2. The pre-state is **unreachable** from `init` — meaning your `inductive` invariant is too weak and needs another fact.',
      ],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['How can a prover help you tell (1) and (2) apart right away?'],
      a: [
        'By running **CTI triage**: automatically searching from `init` to see whether the CTI’s pre-state can be reached, and printing the full witness trace if it can!',
      ],
    },
    {
      kind: 'rule',
      title: 'The First Rule of Triage',
      body: [
        'For any CTI, ask one question first: can its pre-state be reached from `init`? If yes, repair the protocol; if no, strengthen `inductive`.',
      ],
    },
    {
      kind: 'interlude',
      heading: 'Take a deep breath.',
      note: 'You now know the entire mental model of Typed TLA — from atoms and type sizes all the way to fairness and induction across infinity. Time to put Spock to work.',
      reserve: 'This space reserved for Plomeek soup stains.',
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
