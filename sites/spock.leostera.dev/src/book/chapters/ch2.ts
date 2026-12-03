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
    'Learn how states move: initial states, immutable actions, struct updates, pattern matching, require guards, nondeterministic forks, behaviors, and atomic concurrency — one tiny example at a time.',
  blocks: [
    // --- Part 1: impl, init, self, Immutability ---
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'In Chapter 1 our `DeskLamp` sat still on the desk.',
        'Where do we write the rules for how `DeskLamp` starts and moves?',
      ],
      a: [
        'Inside an `impl DeskLamp { ... }` block.',
        'Everything defined inside `impl DeskLamp` belongs to `DeskLamp` — so an action named `init` inside it is called `DeskLamp::init`.',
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
      q: [
        'Now look at this action `turn_on`:',
        'Starting from `DeskLamp { light: Off, presses: 0 }`, what state does `turn_on` produce?',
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
        '`DeskLamp { light: On, presses: 1 }`.',
        '`self` is the **current state** before the step, so `self.presses` is `0`, and `self.presses + 1` is `1`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Starting from `DeskLamp { light: Off, presses: 2 }`, what does `turn_on` produce?'],
      a: ['`DeskLamp { light: On, presses: 3 }`.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Did `turn_on` change `self` in place?'],
      a: [
        'No,',
        'there is no mutation here — no `let mut` anywhere. The old state is still `DeskLamp { light: Off, presses: 2 }`; `turn_on` returned a brand-new next state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Remember `TeaTray { biscuit: Biscuit, tea: Level }` from Chapter 1?',
        'Suppose we want an action `swap_biscuit` that changes `biscuit` to `Shortbread` and leaves `tea` alone.',
        'Do we have to write `tea: self.tea` by hand?',
      ],
      a: [
        'No — write `..self` first inside `Self { ... }`:',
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
      id: 'f7',
      q: [
        'Starting from `TeaTray { biscuit: Digestive, tea: 2 }`, what does `swap_biscuit` produce?',
      ],
      a: [
        '`TeaTray { biscuit: Shortbread, tea: 2 }`.',
        'Notice `tea` stayed `2` automatically.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'And starting from `DeskLamp { light: Off, presses: 1 }`, what does `Self { ..self, light: On }` produce?',
      ],
      a: ['`DeskLamp { light: On, presses: 1 }`.', '`presses` stayed `1` because we did not name it.'],
    },
    {
      kind: 'law',
      title: 'The Law of Immutability',
      body: [
        'An action never changes `self`; it returns a new next state.',
        'Write `Self { ..self, ... }` so every field you do not mention stays identical.',
      ],
    },

    // --- Part 2: match, let, and require ---
    {
      kind: 'qa',
      id: 'f9',
      q: [
        'Now we want one action `press` that flips `Off` to `On`, and `On` back to `Off`.',
        'What does this `match` evaluate to when `self.light` is `Off`?',
      ],
      qCode: {
        look: 'editor',
        text: `match self.light {
    Off => On,
    On => Off,
}`,
      },
      a: ['`On`.', 'The arm `Off => On` matched `self.light`.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['And what does that same `match` evaluate to when `self.light` is `On`?'],
      a: ['`Off`.', 'Every case of the enum must have an arm — you can never leave a variant unhandled.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: [
        'Can `match` also unpack a payload from an enum like `Lamp = | Off | On(Level)`?',
        'What does this evaluate to when `lamp` is `On(3)`?',
      ],
      qCode: {
        look: 'editor',
        text: `match lamp {
    Off => 0,
    On(level) => level,
}`,
      },
      a: ['`3`.', 'The pattern `On(level)` matches `On(3)` and binds `level` to `3`. When `lamp` is `Off`, it evaluates to `0`.'],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: [
        'We can give a temporary value a local name with `let`:',
        'Why does `Self { ..self, light, presses: ... }` work without writing `light: light`?',
      ],
      qCode: {
        look: 'editor',
        text: `let light = match self.light {
    Off => On,
    On => Off,
};
Self { ..self, light, presses: self.presses + 1 }`,
      },
      a: ['Shorthand:', 'when a local name matches a field name, `light` means `light: light`.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: [
        'Wait — what happens if `press` runs when `self.presses` is already `3`?',
      ],
      a: [
        'It tries to make `presses: 4`, which breaks `presses: 0..=3`.',
        'We need a gate at the top of `press` so it only runs while `self.presses < 3`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: [
        'Look at the first line we add to `press`:',
        '`require self.presses < 3;`',
        'When `self` is `DeskLamp { light: Off, presses: 0 }`, is `self.presses < 3` true?',
      ],
      qCode: {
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
      a: ['Yes (`0 < 3`),', 'so `press` is **enabled** and produces `DeskLamp { light: On, presses: 1 }`.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['When `self` is `DeskLamp { light: On, presses: 1 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: Off, presses: 2 }`,', 'because `1 < 3` is true.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['When `self` is `DeskLamp { light: Off, presses: 2 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: On, presses: 3 }`,', 'because `2 < 3` is true.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['And when `self` is `DeskLamp { light: On, presses: 3 }`, what does `press` produce?'],
      a: [
        'Nothing — **zero** next states.',
        'Because `3 < 3` is `false`, `press` is **disabled** here. A false `require` is not a crash; it simply closes the gate on that step.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Guards',
      body: [
        'A `require` is a gate, not an error.',
        'When its condition is `true`, the action may step; when `false`, the action is disabled and produces zero next states.',
      ],
    },

    // --- Part 3: Steps, Behaviors, and Nondeterminism (any) ---
    {
      kind: 'qa',
      id: 'f18',
      q: [
        'Put all four snapshots of `DeskLamp` in a row:',
        '`(Off, 0) → (On, 1) → (Off, 2) → (On, 3)`',
        'What is one arrow called, and what is the whole sequence called?',
      ],
      a: [
        'One arrow `(s, s\')` is a **step**.',
        'The whole sequence starting from `init` is a **behavior**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: [
        'So far, from each state there was at most *one* next state.',
        'Now bring back `Desk { lamp: Lamp, flips: 0..=4 }` from Chapter 1, with two actions: `switch_on(level)` and `switch_off()`.',
        'How do we say *"either switch the lamp on at some `Level`, or switch it off"*?',
      ],
      a: ['With `any`:'],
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
      id: 'f20',
      q: [
        'Starting from `Desk { lamp: Off, flips: 0 }`, which branches of `next` are enabled?',
      ],
      a: [
        '`switch_off()` is disabled (because `lamp` is already `Off`).',
        '`switch_on(level)` is enabled for **all three** levels `1`, `2`, and `3`!',
      ],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['So from `Desk { lamp: Off, flips: 0 }`, how many next states does `next` produce?'],
      a: [
        '`3` next states:',
        '`Desk { lamp: On(1), flips: 1 }`',
        '`Desk { lamp: On(2), flips: 1 }`',
        '`Desk { lamp: On(3), flips: 1 }`',
        '`any` never flips a coin — when the road forks, it produces *every* enabled future.',
      ],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['Now suppose we are at `Desk { lamp: On(2), flips: 1 }`. How many next states does `next` produce?'],
      a: [
        '`1`: `Desk { lamp: Off, flips: 1 }`.',
        'Here `switch_on` is disabled (the lamp is already on), and only `switch_off` is enabled.',
      ],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['And what about `Desk { lamp: Off, flips: 4 }` (assuming `switch_on` requires `self.flips < 4`)?'],
      a: [
        '`0` next states.',
        '`switch_on` is disabled because `flips` is already `4`, and `switch_off` is disabled because the lamp is `Off`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Nondeterminism',
      body: [
        '`any` never chooses at random.',
        'When the road forks across actions or values, every enabled branch is a valid next state.',
      ],
    },

    // --- Part 4: Concurrency as Interleaving & Atomicity ---
    {
      kind: 'qa',
      id: 'f24',
      q: [
        'Now suppose two workers `p1` and `p2` (`type Proc;`) share a single lock (`locked: Bool`).',
        'How do we let either `p1` or `p2` take the next step?',
      ],
      a: [
        'With `any p: Proc { ... }`:',
        'There are no threads and no timers. Concurrency is just `any` letting `p1` and `p2` interleave in every possible order.',
      ],
      aCode: {
        look: 'editor',
        text: `action next(self) -> State {
    any p: Proc {
        any {
            self.look(p),
            self.grab(p),
            self.leave(p),
        }
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f25',
      q: [
        'Let’s walk one interleaving by hand! Each process starts `Idle`, and `locked` starts `false`.',
        'Suppose taking the lock takes **two** actions:',
        '1. `look(p)` requires `Idle` and `!locked`, then moves `p` to `Saw`.',
        '2. `grab(p)` requires `Saw`, then moves `p` to `Critical` and sets `locked: true`.',
        'At the start (`p1: Idle, p2: Idle, locked: false`), which steps are enabled?',
      ],
      a: [
        'Two steps: `look(p1)` and `look(p2)`.',
        '`grab` and `leave` are disabled for both processes because nobody is `Saw` or `Critical` yet.',
      ],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['Follow the `look(p1)` fork. What is the new state?'],
      a: [
        '`p1: Saw, p2: Idle, locked: false`.',
        'Notice that `locked` is *still* `false`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['From `p1: Saw, p2: Idle, locked: false`, how many steps are enabled now?'],
      a: [
        'Two: `grab(p1)` **and** `look(p2)`.',
        'If `grab(p1)` goes next, everything looks fine. What if `look(p2)` goes next instead?',
      ],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['Follow the `look(p2)` fork. What is the new state?'],
      a: [
        '`p1: Saw, p2: Saw, locked: false`.',
        'Both processes looked at the unlocked door and remembered *"it’s free!"*',
      ],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['Now follow `grab(p1)`, and then `grab(p2)`. Where do we land?'],
      a: [
        'After `grab(p1)`: `p1: Critical, p2: Saw, locked: true`.',
        'Is `grab(p2)` still enabled? Yes — `grab(p2)` only checks `p2 == Saw`!',
        'After `grab(p2)`: `p1: Critical, p2: Critical, locked: true`. Both processes are inside `Critical` at the exact same time.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['Why could `look(p2)` slip in between `look(p1)` and `grab(p1)`?'],
      a: [
        'Because `look` and `grab` were written as **two separate actions**.',
        'Nothing can happen *inside* one action, and any enabled step can happen *between* two actions.',
      ],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: [
        'Now fuse checking `!self.locked` and setting `locked: true` into **one** action `enter`:',
        'From `p1: Waiting, p2: Waiting, locked: false`, follow `enter(p1)`. Is `enter(p2)` still enabled?',
      ],
      qCode: {
        look: 'editor',
        text: `action enter(self, p: Proc) -> State {
    require self.pc[p] == Waiting && !self.locked;
    Self {
        ..self,
        pc: self.pc.update(p, Critical),
        locked: true,
    }
}`,
      },
      a: [
        'No,',
        'after `enter(p1)` we are in `p1: Critical, p2: Waiting, locked: true`. Now `!self.locked` is `false`, so `enter(p2)` is immediately disabled until `p1` runs `leave(p1)`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Atomicity',
      body: [
        'Every action is one indivisible step: nothing can interleave inside an action, and anything enabled can interleave between two actions.',
        'When reviewing a specification, always check the grain of each action — splitting one step into two opens a window where another process can step in.',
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
