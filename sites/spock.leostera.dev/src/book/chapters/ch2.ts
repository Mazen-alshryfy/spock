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
  subtitle: 'impl, action, self, ..self, match, let, require, any, behaviors, and atomicity',
  summary:
    'Learn how states move: initial states, immutable actions, struct updates, pattern matching, require guards, nondeterministic forks, behaviors, and atomic concurrency.',
  blocks: [
    // --- Part 1: impl, init, action, self, Immutability ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['Where do we write the rules for how `DeskLamp` starts and moves?'],
      a: [
        'Inside an `impl DeskLamp { ... }` block.',
        'Everything defined inside `impl DeskLamp` belongs to `DeskLamp` — so a rule named `init` inside it is called `DeskLamp::init`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['How do we say what state our desk lamp starts in?'],
      a: [
        'With an `action` named `init` that takes no `self`:',
        'There is no `self` because before the beginning there is no previous state.',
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
      q: ['Can we write an action that turns `DeskLamp` on and adds `1` to `presses`?'],
      a: [
        'Yes,',
        'give the action a parameter named `self` — the **current state** before the step:',
      ],
      aCode: {
        look: 'editor',
        text: `action turn_on(self) -> DeskLamp {
    DeskLamp {
        light: On,
        presses: self.presses + 1,
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Starting from `DeskLamp { light: Off, presses: 0 }`, what does `turn_on` produce?'],
      a: ['`DeskLamp { light: On, presses: 1 }`.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Starting from `DeskLamp { light: Off, presses: 2 }`, what does `turn_on` produce?'],
      a: ['`DeskLamp { light: On, presses: 3 }`.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Starting from `DeskLamp { light: On, presses: 1 }`, what does `turn_on` produce?'],
      a: ['`DeskLamp { light: On, presses: 2 }`.', 'Nothing stopped `turn_on` from running even when `light` was already `On`.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Actions',
      body: [
        'An action describes how a current state `self` can move to a next state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['When `turn_on` runs on `DeskLamp { light: Off, presses: 2 }`, does it change `self` in place?'],
      a: [
        'No,',
        'there is no mutation here — no `let mut` anywhere. The old state is still `DeskLamp { light: Off, presses: 2 }`; `turn_on` returned a new next state.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Immutability',
      body: [
        'An action never changes `self`; it returns a new next state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Can an action change just one field of `TeaTray` — say `biscuit` to `Shortbread` — without writing `tea: self.tea` by hand?'],
      a: [
        'Yes,',
        'write `..self` first inside `Self { ... }`:',
        '`Self` means `TeaTray` (the struct of the `impl`), and `..self` copies every field you did not name.',
      ],
      aCode: {
        look: 'editor',
        text: `action swap_biscuit(self) -> TeaTray {
    Self { ..self, biscuit: Shortbread }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['Starting from `TeaTray { biscuit: Digestive, tea: 2 }`, what does `swap_biscuit` produce?'],
      a: ['`TeaTray { biscuit: Shortbread, tea: 2 }`.', '`tea` stayed `2` automatically.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Starting from `TeaTray { biscuit: Hobnob, tea: 3 }`, what does `swap_biscuit` produce?'],
      a: ['`TeaTray { biscuit: Shortbread, tea: 3 }`.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['Starting from `DeskLamp { light: Off, presses: 1 }`, what does `Self { ..self, light: On }` produce?'],
      a: ['`DeskLamp { light: On, presses: 1 }`.', '`presses` stayed `1` because we did not name it.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Updates',
      body: [
        'Write `Self { ..self, ... }` so every field you do not mention stays identical.',
      ],
    },

    // --- Part 2: match, let, and require ---
    {
      kind: 'qa',
      id: 'f12',
      q: ['Can we choose a result depending on which case of an enum `self.light` holds?'],
      a: [
        'Yes,',
        'with `match`:',
        'Each arm writes a pattern, `=>`, and the value for that case. Every case of the enum must be covered.',
      ],
      aCode: {
        look: 'editor',
        text: `match self.light {
    Off => On,
    On => Off,
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['When `self.light` is `Off`, what does that `match` evaluate to?'],
      a: ['`On`.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['When `self.light` is `On`, what does it evaluate to?'],
      a: ['`Off`.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Can `match` also unpack a value carried inside a case — like `On(level)` in `Lamp`?'],
      a: ['Yes,', 'write a name inside the parentheses to bind the carried value:'],
      aCode: {
        look: 'editor',
        text: `match lamp {
    Off => 0,
    On(level) => level,
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['When `lamp` is `On(3)`, what does that `match` evaluate to?'],
      a: ['`3`.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['When `lamp` is `Off`, what does that `match` evaluate to?'],
      a: ['`0`.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Can we give an intermediate value a local name inside an action?'],
      a: [
        'Yes,',
        'with `let`:',
        'Inside `Self { ..self, light, ... }`, `light` is shorthand for `light: light` whenever the local name matches the field name.',
      ],
      aCode: {
        look: 'editor',
        text: `let light = match self.light {
    Off => On,
    On => Off,
};
Self { ..self, light, presses: self.presses + 1 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['What happens if `press` runs when `self.presses` is already `3`?'],
      a: ['It tries to build `presses: 4`, which breaks the Rule of Ranges for `0..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['Can we put a gate at the top of `press` so it only runs while `self.presses < 3`?'],
      a: ['Yes,', 'with `require`:'],
      aCode: {
        look: 'editor',
        text: `action press(self) -> DeskLamp {
    require self.presses < 3;
    let light = match self.light {
        Off => On,
        On => Off,
    };
    Self { ..self, light, presses: self.presses + 1 }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['When `self` is `DeskLamp { light: Off, presses: 0 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: On, presses: 1 }`,', 'because `0 < 3` is `true`, so `press` is **enabled**.'],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['When `self` is `DeskLamp { light: On, presses: 1 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: Off, presses: 2 }`,', 'because `1 < 3` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['When `self` is `DeskLamp { light: Off, presses: 2 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: On, presses: 3 }`,', 'because `2 < 3` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['When `self` is `DeskLamp { light: On, presses: 3 }`, what does `press` produce?'],
      a: [
        'Nothing — **zero** next states.',
        'Because `3 < 3` is `false`, `press` is **disabled** here. A false `require` is not an error; it simply closes the gate on that step.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Guards',
      body: [
        'A `require` is a gate, not an error.',
        'When its condition is `false`, the action is disabled and produces zero next states.',
      ],
    },

    // --- Part 3: Steps, Behaviors, and Nondeterminism (any) ---
    {
      kind: 'qa',
      id: 'f25',
      q: ['In `(Off, 0) → (On, 1) → (Off, 2) → (On, 3)`, what is one arrow called?'],
      a: ['A **step** — a pair `(s, s\')` where an action moves from `s` to `s\'`.'],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['And what is the whole sequence starting from `init` called?'],
      a: ['A **behavior**.', 'A specification is simply a machine that defines which behaviors are allowed.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['Can one state have more than one possible next step — like `Desk` either switching on at some `Level`, or switching off?'],
      a: ['Yes,', 'with `any`:'],
      aCode: {
        look: 'editor',
        text: `action next(self) -> Desk {
    any {
        any level: Level {
            self.switch_on(level)
        },
        self.switch_off(),
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['Does `any` pick one branch at random?'],
      a: [
        'No,',
        '`any` means **nondeterminism**: the road forks into every enabled branch at once.',
      ],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['Starting from `Desk { lamp: Off, flips: 0 }`, how many next states does `next` produce?'],
      a: [
        '`3` next states:',
        '`Desk { lamp: On(1), flips: 1 }`',
        '`Desk { lamp: On(2), flips: 1 }`',
        '`Desk { lamp: On(3), flips: 1 }`',
        '`switch_off()` is disabled because `lamp` is already `Off`, while `switch_on(level)` is enabled for all three levels.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['From `Desk { lamp: On(2), flips: 1 }`, how many next states does `next` produce?'],
      a: [
        '`1`: `Desk { lamp: Off, flips: 1 }`.',
        '`switch_on` is disabled because the lamp is already on, and only `switch_off` is enabled.',
      ],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['From `Desk { lamp: Off, flips: 4 }` (when `switch_on` requires `self.flips < 4`), how many next states does `next` produce?'],
      a: ['`0` next states.', 'Both `switch_on` and `switch_off` are disabled.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Nondeterminism',
      body: [
        '`any` never chooses at random.',
        'When the road forks across actions or values, every enabled branch is a valid next state.',
      ],
    },

    // --- Part 4: Concurrency as Interleaving & Atomicity ---
    {
      kind: 'qa',
      id: 'f32',
      q: ['If two workers `p1` and `p2` share a lock (`locked: Bool`), how do we model both of them running concurrently?'],
      a: [
        'With `any` — letting either `p1` or `p2` take the next step.',
        'There are no threads and no timers. Concurrency is just `any` letting `p1` and `p2` interleave in every possible order.',
      ],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: [
        'Suppose each worker has a status `| Idle | Saw | Critical`, and taking the lock takes two separate actions:',
        '`look` requires `Idle` and `!locked`, then moves the worker to `Saw`.',
        '`grab` requires `Saw`, then moves the worker to `Critical` and sets `locked` to `true`.',
        'From `p1: Idle, p2: Idle, locked: false`, which steps are enabled?',
      ],
      a: [
        'Two steps: `look(p1)` and `look(p2)`.',
        '`grab` and `leave` are disabled because nobody is `Saw` or `Critical` yet.',
      ],
    },
    {
      kind: 'qa',
      id: 'f34',
      q: ['After `look(p1)`, what is the new state?'],
      a: ['`p1: Saw, p2: Idle, locked: false`.', 'Notice that `locked` is still `false`.'],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['From `p1: Saw, p2: Idle, locked: false`, is `grab(p1)` enabled?'],
      a: ['Yes,', 'because `p1` is `Saw`.'],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['From that very same state `p1: Saw, p2: Idle, locked: false`, is `look(p2)` also enabled?'],
      a: ['Yes,', 'because `p2` is `Idle` and `!locked` is still `true`.'],
    },
    {
      kind: 'qa',
      id: 'f37',
      q: ['If `look(p2)` runs next, what is the new state?'],
      a: [
        '`p1: Saw, p2: Saw, locked: false`.',
        'Both workers checked the unlocked door and remembered it was free.',
      ],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['From `p1: Saw, p2: Saw, locked: false`, what happens after `grab(p1)`?'],
      a: ['`p1: Critical, p2: Saw, locked: true`.'],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['From `p1: Critical, p2: Saw, locked: true`, is `grab(p2)` still enabled?'],
      a: [
        'Yes,',
        'because `grab(p2)` only checks `p2 == Saw`. Taking `grab(p2)` lands in `p1: Critical, p2: Critical, locked: true` — both workers inside `Critical` at the same time.',
      ],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['Why could `look(p2)` slip in between `look(p1)` and `grab(p1)`?'],
      a: [
        'Because `look` and `grab` were **two separate actions**.',
        'Nothing can happen inside one action, and any enabled step can happen between two actions.',
      ],
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['What if we fuse checking `!locked` and setting `locked: true` into **one** action `enter`?'],
      a: [
        'Then from `p1: Waiting, p2: Waiting, locked: false`, whichever worker runs `enter` first moves to `Critical` **and** flips `locked` to `true` in that very same step.',
      ],
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['After `enter(p1)` lands in `p1: Critical, p2: Waiting, locked: true`, is `enter(p2)` still enabled?'],
      a: [
        'No,',
        'because `!locked` is now `false`. `p2` cannot enter until `p1` runs `leave(p1)`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Atomicity',
      body: [
        'Every action is one indivisible step: nothing can interleave inside an action, and anything enabled can interleave between two actions.',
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
