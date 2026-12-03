import type { Chapter } from '../types.ts';

const JUGS_SPEC = `// Die Hard 3: with a 3-gallon jug and a 5-gallon jug, measure out 4 gallons.

struct State {
    big: 0..=5,
    small: 0..=3,
}

fn min(a: Int, b: Int) -> Int {
    if a < b { a } else { b }
}

impl State {
    action init() -> State {
        State { big: 0, small: 0 }
    }

    action fill_small(self) -> State {
        Self { ..self, small: 3 }
    }

    action fill_big(self) -> State {
        Self { ..self, big: 5 }
    }

    action empty_small(self) -> State {
        Self { ..self, small: 0 }
    }

    action empty_big(self) -> State {
        Self { ..self, big: 0 }
    }

    action small_into_big(self) -> State {
        let big = min(self.big + self.small, 5);
        State { big, small: self.small - (big - self.big) }
    }

    action big_into_small(self) -> State {
        let small = min(self.big + self.small, 3);
        State { big: self.big - (small - self.small), small }
    }

    action next(self) -> State {
        any {
            self.fill_small(),
            self.fill_big(),
            self.empty_small(),
            self.empty_big(),
            self.small_into_big(),
            self.big_into_small(),
        }
    }

    fn not_solved(self) -> Bool {
        self.big != 4
    }
}

model die_hard {
    init = State::init;
    next = State::next;
    invariants = [State::not_solved];
}`;

const SWITCH_DEADLOCK = `// A switch that stops after 3 presses, without declaring valid terminal states.

type Light = | Off | On

struct State {
    light: Light,
    presses: 0..=3,
}

impl State {
    action init() -> State {
        State { light: Off, presses: 0 }
    }

    action press(self) -> State {
        require self.presses < 3;
        let light = match self.light { Off => On, On => Off };
        Self { ..self, light, presses: self.presses + 1 }
    }

    action next(self) -> State {
        self.press()
    }
}

model switch {
    init = State::init;
    next = State::next;
}`;

export const ch3: Chapter = {
  number: 3,
  slug: '3-jugs-and-dead-ends',
  title: 'Jugs, Breadcrumbs, and Dead Ends',
  subtitle: 'fn, if, ==>, all, reachability, invariants, BFS, and deadlocks',
  summary:
    'Introduce pure functions, implication, universal quantifiers, reachability, invariants, shortest counterexamples via breadth-first search, and deadlocks — one tiny step at a time.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Remember our light switch from Chapter 1: `struct State { light: Light, presses: 0..=3 }`.',
        'We counted **8** states that fit inside that type. Starting from `(Off, 0)` and pressing up to three times, is `(On, 0)` ever visited?',
      ],
      a: [
        'No,',
        'only **4** states are ever **reachable**: `(Off, 0) → (On, 1) → (Off, 2) → (On, 3)`.',
        'Types draw the box of what is shaped legally; `init` and `next` carve out the smaller island of **reachable states**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'So far every rule we wrote began with `action`.',
        'What keyword begins a *pure* calculation — one that never forks and always returns a single value?',
      ],
      a: ['`fn`:', 'Notice `if a < b { a } else { b }` is an expression: it evaluates to `a` or `b`, so it needs no `return` keyword.'],
      aCode: {
        look: 'editor',
        text: `fn min(a: Int, b: Int) -> Int {
    if a < b { a } else { b }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Can a `fn` use `require` or `any` to fork into several next states?'],
      a: [
        'No,',
        'forking belongs strictly to `action`. A `fn` always answers one definite value.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Now let’s meet a new arrow: `==>` (read *"implies"*, or *"if … then …"*).',
        'Is `true ==> true` true or false?',
      ],
      a: ['True.', 'When the left side holds and the right side holds, the promise holds.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Is `true ==> false` true or false?'],
      a: ['False!', 'That is the **only** way an implication fails: the condition on the left happened, and the promise on the right broke.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Is `false ==> false` true or false?'],
      a: ['True!', 'When the condition on the left never happened, the promise is never broken. (`false ==> true` is true for the same reason.)'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'Now look at the keyword `all`:',
        'Read this function aloud.',
      ],
      qCode: {
        look: 'editor',
        text: `fn mutual_exclusion(self) -> Bool {
    all p: Proc, q: Proc {
        self.pc[p] == Critical && self.pc[q] == Critical ==> p == q
    }
}`,
      },
      a: [
        '*"For every process `p` and every process `q`, if `p` is in `Critical` and `q` is in `Critical`, then `p` and `q` must be the same process."*',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'What do we call a `fn(self) -> Bool` like `mutual_exclusion` that must return `true` in **every reachable state**?',
      ],
      a: ['An **invariant**.', 'And a finite behavior from `init` whose last state makes it return `false` is called a **counterexample**.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: [
        'Now for a puzzle! You stand at a fountain with a 5-gallon jug (`big: 0..=5`) and a 3-gallon jug (`small: 0..=3`), both empty.',
        'You may fill either jug, empty either jug, or pour one into the other. You want **4 gallons** in `big`.',
        'If we write `fn not_solved(self) -> Bool { self.big != 4 }` as an invariant, what will a counterexample give us?',
      ],
      a: [
        'The **solution** to the puzzle!',
        'You dare the checker: *"I bet `big` can never equal `4`."* When it proves you wrong, the counterexample *is* the exact sequence of pours.',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: [
        'Suppose `big` holds `5` and `small` holds `0`.',
        'What does `big_into_small` produce?',
      ],
      qCode: {
        look: 'editor',
        text: `action big_into_small(self) -> State {
    let small = min(self.big + self.small, 3);
    State { big: self.big - (small - self.small), small }
}`,
      },
      a: [
        '`State { big: 2, small: 3 }`.',
        'Because `min(5 + 0, 3)` is `3`, so `3` gallons leave `big` (`5 - 3 = 2`) and enter `small`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: [
        'There are two ways to measure 4 gallons: one takes **7 states** (starting with `fill_big`), and another takes **9 states** (starting with `fill_small`).',
        'If we explore states **layer by layer** — every state 1 step from `init`, then every new state 2 steps away, then 3 — which solution do we hit first?',
      ],
      a: [
        'Always the **shortest** one — 7 states!',
        '1. `init`: `big = 0, small = 0`',
        '2. `fill_big`: `big = 5`',
        '3. `big_into_small`: `big = 2, small = 3`',
        '4. `empty_small`: `small = 0`',
        '5. `big_into_small`: `big = 0, small = 2`',
        '6. `fill_big`: `big = 5`',
        '7. `big_into_small`: `big = 4, small = 3`',
        'Exploring layer by layer is called **Breadth-First Search (BFS)**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: [
        'You could fill `big`, empty `big`, fill `big`, empty `big` forever.',
        'Why does BFS still finish in `14` distinct states (`73` transitions generated)?',
      ],
      a: [
        'Because BFS remembers every **distinct state** it has already visited.',
        'Whenever a step lands back on an already-seen `(big, small)` pair, BFS skips exploring it a second time.',
      ],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: [
        'Some checkers save memory by remembering only a 64-bit hash *fingerprint* of each visited state instead of the exact state.',
        'Why is storing **exact** canonical states safer?',
      ],
      a: [
        'Because two different states can collide on a 64-bit hash — making the checker think *"seen it!"* and skip a bug. With exact states, hash collisions are impossible.',
      ],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: [
        'One last surprise! Remember our light switch at `(On, 3)`, where `require self.presses < 3;` disabled `press`?',
        'How many outgoing steps exist from `(On, 3)`?',
      ],
      a: [
        'Zero.',
        'A reachable state with **zero** outgoing steps is called a **deadlock**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['When a system *is* supposed to stop at `(On, 3)`, how do we tell the difference between a valid finish and an accidental deadlock?'],
      a: [
        'Name the valid finished states with a `fn(self) -> Bool` (such as `fn worn_out(self) -> Bool { self.presses == 3 }`) and mark it as `terminal`.',
        'Then stopping at `presses == 3` is fine, while getting stuck at `presses == 1` still fails loudly!',
      ],
    },
    {
      kind: 'interlude',
      heading: 'Now go get a biscuit and a mug of tea.',
      note: 'You already think in states, actions, behaviors, reachability, invariants, BFS, and deadlocks.',
      reserve: 'This space reserved for biscuit crumbs.',
    },
    {
      kind: 'law',
      title: 'The Law of Invariants',
      body: [
        'An invariant is a promise about every reachable state.',
        'Breadth-first search finds a shortest counterexample to any broken promise — and never trust a green check until you have broken a guard on purpose and watched it fail.',
      ],
    },
  ],
  files: [
    { filename: 'jugs.spock', content: JUGS_SPEC },
    { filename: 'switch_deadlock.spock', content: SWITCH_DEADLOCK },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'jugs.spock',
      expectExit: 12,
      expectContains: [
        'invariant State::not_solved is violated',
        '7 states:',
        'State::fill_big',
        'State::big_into_small',
        '14 distinct states, depth 7 (73 generated',
      ],
    },
    {
      command: 'check',
      specFile: 'switch_deadlock.spock',
      expectExit: 11,
      expectContains: [
        'error: deadlock',
        '4 distinct states, depth 4 (4 generated',
      ],
    },
  ],
};
