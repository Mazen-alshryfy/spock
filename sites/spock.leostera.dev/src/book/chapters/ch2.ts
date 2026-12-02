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
  subtitle: 'actions, require, immutable updates, and nondeterminism',
  summary:
    'Turn snapshots into motion: how init, next, require, immutable struct updates, and nondeterministic any model concurrent interleavings and catch a classic race condition in 5 states.',
  epigraph: {
    quote: 'When you come to a fork in the road, take both.',
    by: 'The Model Checker',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'In Chapter 1 we had a `struct State`. Now we want the world to *move*.',
        'What is the difference between a `fn` and an `action` in Spock?',
      ],
      choices: [
        {
          label: 'A `fn` computes one pure answer from a state; an `action` describes zero, one, or many possible next states.',
          correct: true,
        },
        {
          label: 'An `action` mutates `self` in place with `let mut`, while a `fn` cannot.',
          hint: 'Spock has no `let mut` at all! Every value is immutable — actions *return* new states.',
        },
        {
          label: 'They are synonyms; `action` is just decorative.',
          hint: 'They are quite different: only actions can use `require`, `any`, and `one_of` to branch into multiple next states.',
        },
      ],
      a: [
        '**A `fn` is pure and deterministic; an `action` describes possible steps.**',
        'A `fn` always gives back one value (like a `Bool` for an invariant). An `action` may be disabled (0 next states), deterministic (1 next state), or nondeterministic (a whole fork of next states!).',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'Look at this action for starting a process toward a lock:',
        'Why is `self.locked` not mentioned in the return expression?',
      ],
      qCode: {
        look: 'editor',
        title: 'want.spock',
        text: `action want(self, p: Proc) -> State {
    require self.pc[p] == Idle;
    Self { ..self, pc: self.pc.update(p, Waiting) }
}`,
      },
      choices: [
        {
          label: '`..self` copies every field we didn’t name, so `locked` stays unchanged automatically.',
          correct: true,
        },
        {
          label: 'We forgot `UNCHANGED locked` — so `locked` could turn into anything!',
          hint: 'That’s a famous TLA+ gotcha, and Spock eliminates it! `Self { ..self, ... }` keeps every unmentioned field identical to `self`.',
        },
        {
          label: '`locked` resets to `false` on every step.',
          hint: 'Not at all — `..self` preserves the current value of `self.locked`.',
        },
      ],
      a: [
        '**`..self` preserves every field you don’t mention.**',
        'If you have ever written TLA+, you remember hunting down missing `UNCHANGED` variables. In Spock, `Self { ..self, pc: ... }` is an immutable record update: `..self` comes first, and only the fields you name change.',
        'Notice `self.pc.update(p, Waiting)` too — maps are immutable as well! `.update(k, v)` returns a new map identical to `self.pc` except at key `p`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'What does `require self.pc[p] == Idle;` do when `self.pc[p]` is `Waiting`?',
      ],
      choices: [
        {
          label: 'It is a guard: `want(p)` is simply disabled here and produces zero next states.',
          correct: true,
        },
        {
          label: 'It crashes the model checker with a failed assertion.',
          hint: 'A failed `require` is *not* an error! It just says "this action cannot happen right now." (Invariants are what fail the check.)',
        },
        {
          label: 'It makes `want(p)` return `self` unchanged.',
          hint: 'Careful! Returning `self` would be a self-loop step. A false `require` produces *no* successor at all.',
        },
      ],
      a: [
        '**It disables the action in that state.**',
        'Think of `require` as the velvet rope in front of an action. If the condition is false, that branch quietly produces zero successors. If *every* branch of `next` is disabled in a state, then that state has no way forward — a *deadlock* (which we will meet up close in Chapter 3!).',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Suppose two processes `p1` and `p2` share a kitchen — or a lock. Neither waits politely for the other; either one might take the next step.',
        'How do we say "some process `p` takes one of its actions" in `action next`?',
      ],
      qCode: {
        look: 'editor',
        title: 'next.spock',
        text: `action next(self) -> State {
    any p: Proc {
        any { self.look(p), self.grab(p), self.leave(p) }
    }
}`,
      },
      choices: [
        {
          label: 'Spock branches on every `p` in `Proc` and every enabled action in `any { ... }`, exploring all interleavings.',
          correct: true,
        },
        {
          label: 'Spock picks one random process `p` at runtime and ignores the rest.',
          hint: 'A model checker does *not* flip a coin! `any` explores *every* choice, so no unlucky scheduling can slip past.',
        },
        {
          label: 'Spock runs `look`, `grab`, and `leave` sequentially in one step.',
          hint: 'They are inside `any { ... }`, which is a fork in the road — one enabled branch per step, not a sequence.',
        },
      ],
      a: [
        '**`any` is how we model concurrency: the checker explores *every* fork in the road.**',
        'We do not write threads, OS schedulers, or `sleep(10ms)` hoping to trigger a race. We write `any p: Proc { ... }`, and Spock tries *every* possible interleaving of `p1` and `p2` — including the nastiest one imaginable.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'Let’s test a tempting shortcut! Imagine a lock implemented in *two* separate steps:',
        '1. `look(p)`: check `!self.locked` and remember you `Saw` it free.',
        '2. `grab(p)`: walk into `Critical` and set `locked = true`.',
        'Can `p1` and `p2` both end up in `Critical` at the same time?',
      ],
      qCode: {
        look: 'editor',
        title: 'racy.spock',
        text: RACY_LOCK,
      },
      choices: [
        {
          label: 'Yes! Both can `look` while `locked == false`, and then both `grab`.',
          correct: true,
        },
        {
          label: 'No — `look(p)` checks `!self.locked`, so the second process is blocked.',
          hint: 'Look closely at `look(self, p)`: does `look` set `locked = true`? Not yet! Between `look(p1)` and `grab(p1)`, `locked` is *still* `false`!',
        },
        {
          label: 'Only if there are 3 or more processes.',
          hint: 'Two is already plenty for trouble! Trace `look(p1)`, then `look(p2)` before `p1` gets to `grab`.',
        },
      ],
      a: [
        '**Yes — a classic check-then-act race condition!**',
        'Between `p1` looking and `p1` grabbing, `p2` slips in and looks too. Both see `locked == false`, and both stroll straight into `Critical`.',
        'Let’s ask `spock check racy.spock` to find it for us:',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check racy.spock',
        text: `$ spock check racy.spock --no-cache
error: invariant State::mutual_exclusion is violated
  --> racy.spock:36:8
   |
36 |     fn mutual_exclusion(self) -> Bool {
   |        ^^^^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::init
       pc = {p1 -> Idle, p2 -> Idle}
       locked = false
  2  State::look(p1)
       pc[p1] = Saw
  3  State::look(p2)
       pc[p2] = Saw
  4  State::grab(p1)
       pc[p1] = Critical
       locked = true
  5  State::grab(p2)
       pc[p2] = Critical
two: 9 distinct states, depth 5 (13 generated in 0.01 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Look at how Spock printed step 5 in that trace:',
        '`5  State::grab(p2)` followed only by `pc[p2] = Critical`.',
        'Where did `pc[p1]` and `locked` go?',
      ],
      choices: [
        {
          label: 'Spock prints state *diffs*: state 1 is printed in full, and each later step shows only what changed.',
          correct: true,
        },
        {
          label: '`pc[p1]` was deleted from the map when `p2` grabbed the lock.',
          hint: 'Nope! `pc[p1]` is still `Critical` and `locked` is still `true` — nothing changed them on step 5.',
        },
        {
          label: 'Spock hides fields whose values are `true`.',
          hint: 'Look at step 4: `locked = true` *was* printed there, because step 4 changed `locked` from `false` to `true`!',
        },
      ],
      a: [
        '**Spock prints diffs!**',
        'State 1 shows the whole snapshot. Every step after that shows *only* the fields (and map entries, like `pc[p2]`) that changed — plus the exact action name and arguments (`State::grab(p2)`) that caused the change.',
      ],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'Look at `mutual_exclusion` in `racy.spock`:',
        '`self.pc[p] == Critical && self.pc[q] == Critical ==> p == q`',
        'What does the arrow `==>` mean?',
      ],
      choices: [
        {
          label: 'Logical implication ("if … then …"): if both `p` and `q` are in `Critical`, they must be the same process.',
          correct: true,
        },
        {
          label: 'It is a `match` arm arrow, like `=>`.',
          hint: 'Close! `match` uses the short arrow `=>`, while logical implication ("if A then B") uses the long arrow `==>`.',
        },
        {
          label: 'It checks that `p` transitions to `q` on the next step.',
          hint: '`mutual_exclusion` takes only `self` — it’s a pure Boolean check on a single state!',
        },
      ],
      a: [
        '**Logical implication: "if … then …".**',
        'Read it aloud: *"for all `p` and `q`, if `p` is in `Critical` and `q` is in `Critical`, then `p` and `q` are the very same process."* Whenever the left side of `==>` is `false`, the whole implication is immediately `true` (and short-circuits without evaluating the right side).',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'Now suppose we fuse the check and the lock acquisition into one atomic step `enter`:',
        '`require self.pc[p] == Waiting && !self.locked;`',
        '`Self { ..self, pc: self.pc.update(p, Critical), locked: true }`',
        'Can two processes still sneak into `Critical` together?',
      ],
      qCode: {
        look: 'editor',
        title: 'atomic_lock.spock',
        text: ATOMIC_LOCK,
      },
      choices: [
        {
          label: 'No! Checking `!self.locked` and setting `locked: true` happen in one indivisible step.',
          correct: true,
        },
        {
          label: 'Yes — `p2` can still interrupt halfway through `enter(p1)`.',
          hint: 'In TLA+ and Spock, every action step is *atomic*: nothing can interleave between a `require` and its returned `Self { ... }`. To model a gap, you split it into two actions — just like `look` and `grab`!',
        },
        {
          label: 'We can’t tell without testing with 100 threads.',
          hint: 'Because `spock check` exhaustively checks every reachable state of `two`, it proves `mutual_exclusion` for two processes in 0.00 seconds!',
        },
      ],
      a: [
        '**No — the race is gone!**',
        'In Spock, each action represents one **atomic grain of execution**. When you want to check whether a gap between two lines of code is dangerous, split them into two actions (`look` and `grab`). When hardware or a mutex makes them indivisible (like compare-and-swap), write them as one action (`enter`).',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check atomic_lock.spock',
        text: `$ spock check atomic_lock.spock --no-cache
two: ok, 8 distinct states, depth 4 (15 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'law',
      title: 'The Law of Actions',
      body: [
        'An action never mutates `self`; it returns the next states the world is allowed to step to, with `..self` keeping everything else untouched.',
        'One action is one atomic step. Whenever two things can happen in either order, write `any` and let the checker walk every fork in the road.',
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
