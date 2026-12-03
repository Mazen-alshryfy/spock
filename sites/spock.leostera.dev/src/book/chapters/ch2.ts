import type { Chapter } from '../types.ts';

const RACY_LOCK = `// A lock taken in two steps: look, then grab. Can two processes both get in?

type Proc;

type Pc = | Idle | Saw | Critical

struct State {
    pc: Map<Proc, Pc>,
    locked: Bool,
}

impl State {
    action init() -> State {
        State { pc: { p -> Idle for p: Proc }, locked: false }
    }

    action look(self, p: Proc) -> State {
        require self.pc[p] == Idle && !self.locked;
        Self { ..self, pc: self.pc.update(p, Saw) }
    }

    action grab(self, p: Proc) -> State {
        require self.pc[p] == Saw;
        Self { ..self, pc: self.pc.update(p, Critical), locked: true }
    }

    action leave(self, p: Proc) -> State {
        require self.pc[p] == Critical;
        Self { ..self, pc: self.pc.update(p, Idle), locked: false }
    }

    action next(self) -> State {
        any p: Proc { any { self.look(p), self.grab(p), self.leave(p) } }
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

const ATOMIC_LOCK = `// The fixed lock: checking and taking happen in one atomic step.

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

export const ch2: Chapter = {
  number: 2,
  slug: '2-forks-in-the-road',
  title: 'Forks in the Road',
  subtitle: 'impl, action, self, ..self, let, match, require, any, and behaviors',
  summary:
    'Introduce every building block of motion one keyword at a time: init, actions, immutable updates, match, require guards, nondeterministic any, behaviors, and atomic concurrency.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'In Chapter 1 our `DeskLamp` sat still in a single snapshot.',
        'Where do we write the rules for how `DeskLamp` starts and moves?',
      ],
      a: [
        'Inside an `impl DeskLamp { ... }` block.',
        'Everything defined inside `impl DeskLamp` belongs to `DeskLamp` — so `init` inside it is called `DeskLamp::init`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['How do we say what state our desk lamp starts in?'],
      a: [
        'With an `action` named `init` that takes no `self`:',
        'Because before the beginning, there is no previous state.',
      ],
      aCode: {
        look: 'editor',
        text: `action init() -> DeskLamp {
    DeskLamp { light: Off, presses: 0 }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Now suppose we want an action that turns the lamp `On` and adds `1` to `presses`:',
        'What is `self`?',
      ],
      qCode: {
        look: 'editor',
        text: `action turn_on(self) -> DeskLamp {
    DeskLamp {
        light: On,
        presses: self.presses + 1,
    }
}`,
      },
      a: [
        '`self` is the **current state** before the step.',
        'Starting from `DeskLamp { light: Off, presses: 0 }`, `turn_on` produces `DeskLamp { light: On, presses: 1 }`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Did `turn_on` mutate `self`?'],
      a: [
        'No,',
        'there is no mutation in Typed TLA — no `let mut` anywhere. `self` is still `DeskLamp { light: Off, presses: 0 }`; `turn_on` returned a new next state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'What if a struct has ten fields and an action only changes `light`?',
        'Do we have to copy the other nine fields by hand?',
      ],
      a: [
        'No — write `Self { ..self, light: On }`.',
        '`Self` means `DeskLamp` (the type of the `impl`), and `..self` copies every field you did not name. Whatever you leave unmentioned stays untouched.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'What does this `match` expression evaluate to when `self.light` is `Off`?',
      ],
      qCode: {
        look: 'editor',
        text: `match self.light { Off => On, On => Off }`,
      },
      a: [
        '`On`.',
        '`match` inspects an enum and picks the arm whose pattern matches, using `=>`. Every possible variant must be covered — you can never forget a case.',
      ],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'We can bind that result to a local name with `let`:',
        'Why can we write `Self { ..self, light, presses: ... }` without writing `light: light`?',
      ],
      qCode: {
        look: 'editor',
        text: `let light = match self.light { Off => On, On => Off };
Self { ..self, light, presses: self.presses + 1 }`,
      },
      a: [
        'Shorthand.',
        'When a local variable has the exact same name as a struct field, `light` is short for `light: light`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'Now watch what happens if we add one line at the top of `press`:',
        '`require self.presses < 3;`',
        'When `self.presses` is `2`, what does `press` return?',
      ],
      qCode: {
        look: 'editor',
        text: `action press(self) -> DeskLamp {
    require self.presses < 3;
    let light = match self.light { Off => On, On => Off };
    Self { ..self, light, presses: self.presses + 1 }
}`,
      },
      a: [
        '`DeskLamp { light: On, presses: 3 }` (assuming `self.light` was `Off`).',
        'Because `2 < 3` is `true`, so `require` lets the step proceed.',
      ],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['And when `self.presses` is `3`, what does `press` return?'],
      a: [
        'Nothing — **zero** next states.',
        'When a `require` condition is `false`, that action is **disabled**. It is not an error; it simply says *"this step cannot happen from here."*',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: [
        'Start at `init` and apply `press` until it stops:',
        '`(Off, 0) → (On, 1) → (Off, 2) → (On, 3)`',
        'What is one arrow `(s, s\')` called, and what is the whole sequence called?',
      ],
      a: [
        'One arrow is a **step**.',
        'The whole sequence from `init` is a **behavior**.',
        'A specification in Typed TLA is simply a machine that defines *which behaviors are allowed*.',
      ],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: [
        'Now suppose from one state, *either* action `a` *or* action `b` could happen next:',
        '`any { self.a(), self.b() }`',
        'Does `any` pick one at random?',
      ],
      a: [
        'No,',
        '`any` means **nondeterminism**: the road forks into *both* futures. Every enabled branch inside `any` produces its own next state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: [
        'What about `any p: Proc { self.step(p) }` when `Proc` has `{p1, p2}`?',
      ],
      a: [
        'It forks across **every** process `p` in `Proc`: `self.step(p1)` *and* `self.step(p2)`.',
        'That is how Typed TLA models concurrency — no threads, no `sleep`, no OS scheduler, just `any` letting every process take a step in every possible interleaving.',
      ],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: [
        'Let’s trace a fork by hand. Suppose `p1` and `p2` share a lock (`locked: Bool`), and each process has a program counter (`Idle`, `Saw`, or `Critical`).',
        'Suppose taking the lock takes **two** separate actions: first `look(p)` checks `!self.locked` and sets `p` to `Saw`; later `grab(p)` moves `p` from `Saw` to `Critical` and sets `locked = true`.',
        'Starting from `p1: Idle, p2: Idle, locked: false`, what happens after `look(p1)`?',
      ],
      a: [
        '`p1: Saw, p2: Idle, locked: false`.',
        'Notice `locked` is *still* `false`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['From `p1: Saw, p2: Idle, locked: false`, is `look(p2)` enabled?'],
      a: [
        'Yes,',
        'because `p2` is `Idle` and `!self.locked` is still `true`. Taking `look(p2)` reaches `p1: Saw, p2: Saw, locked: false`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Now what happens if `grab(p1)` runs, and then `grab(p2)` runs?'],
      a: [
        '`grab(p1)` moves `p1` to `Critical` and sets `locked = true`.',
        'Then `grab(p2)` only checks `self.pc[p2] == Saw` — so `p2` moves to `Critical` **too**. Both processes are inside `Critical` at the exact same time.',
      ],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Why did `p2` manage to sneak in between `look(p1)` and `grab(p1)`?'],
      a: [
        'Because they were **two separate actions**.',
        'In Typed TLA, every action is one **atomic step**: nothing can interleave *inside* an action, and anything enabled can interleave *between* two actions.',
      ],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: [
        'If we fuse checking `!self.locked` and setting `locked: true` into **one** action `enter`, can `p2` still sneak in?',
      ],
      qCode: {
        look: 'editor',
        text: `action enter(self, p: Proc) -> State {
    require self.pc[p] == Waiting && !self.locked;
    Self { ..self, pc: self.pc.update(p, Critical), locked: true }
}`,
      },
      a: [
        'No,',
        'checking `!self.locked` and setting `locked: true` happen in one indivisible step. Whichever process enters first locks the door before anyone else can look.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Actions',
      body: [
        'An action never mutates `self`; it returns the next states the world may step to in one atomic grain of time.',
        'Whenever two things can happen in either order, write `any` — concurrency is just nondeterminism over atomic steps.',
      ],
    },
  ],
  files: [
    { filename: 'racy.spock', content: RACY_LOCK },
    { filename: 'atomic_lock.spock', content: ATOMIC_LOCK },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'racy.spock',
      expectExit: 12,
      expectContains: [
        'invariant State::mutual_exclusion is violated',
        'State::look(p1)',
        'State::look(p2)',
        'State::grab(p1)',
        'State::grab(p2)',
        '9 distinct states, depth 5 (13 generated',
      ],
    },
    {
      command: 'check',
      specFile: 'atomic_lock.spock',
      expectExit: 0,
      expectContains: ['two: ok, 8 distinct states, depth 4 (15 generated'],
    },
  ],
};
