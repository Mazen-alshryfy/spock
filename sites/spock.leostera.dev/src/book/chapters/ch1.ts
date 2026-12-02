import type { Chapter } from '../types.ts';

const SWITCH_BUG = `// A light switch that remembers how often it was pressed.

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

const SWITCH_OK = `// The same switch, retiring neatly after its third press.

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

    fn worn_out(self) -> Bool {
        self.presses == 3
    }

    action next(self) -> State {
        self.press()
    }
}

model switch {
    init = State::init;
    next = State::next;
    terminal = State::worn_out;
}`;

const LAMP_SPEC = `// A desk lamp with a three-level dimmer.

type Level = 1..=3;

type Lamp = | Off | On(Level)

struct State {
    lamp: Lamp,
    flips: 0..=4,
}

impl State {
    action init() -> State {
        State { lamp: Off, flips: 0 }
    }

    action switch_on(self, level: Level) -> State {
        require self.lamp == Off && self.flips < 4;
        Self { ..self, lamp: On(level), flips: self.flips + 1 }
    }

    action switch_off(self) -> State {
        require self.lamp != Off;
        Self { ..self, lamp: Off }
    }

    action next(self) -> State {
        any {
            any level: Level { self.switch_on(level) },
            self.switch_off(),
        }
    }

    fn not_too_bright(self) -> Bool {
        self.lamp != On(3)
    }
}

model lamp {
    init = State::init;
    next = State::next;
    deadlock = false;
}

model glare {
    ..lamp;
    invariants = [State::not_too_bright];
}`;

export const ch1: Chapter = {
  number: 1,
  slug: '1-lamps-and-boxes',
  title: 'Lamps, Boxes, and Biscuits',
  subtitle: 'states, structs, enums, atoms, and bounded ranges',
  summary:
    'Start from zero: what a state is, how Spock describes shapes of data with structs, enums, atoms, and bounded ranges, and why you never have to write TypeOK by hand.',
  epigraph: {
    quote: 'Before we can ask what a system might do, we must agree on what the world looks like right now.',
    by: 'The Desk Lamp',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Look at the lamp on your desk. Right now it is off, and nobody has touched the switch yet.',
        'If you take a photograph of everything that matters about the lamp at this exact instant, what have you captured?',
      ],
      choices: [
        {
          label: 'A *state*.',
          correct: true,
        },
        {
          label: 'An *algorithm*.',
          hint: 'Not yet! An algorithm tells us how things change over time. Right now we only took a still photograph.',
        },
        {
          label: 'A *bug*.',
          hint: 'Poor lamp — it hasn’t even been turned on yet! A still snapshot of the world isn’t a bug.',
        },
      ],
      a: [
        '**A state.**',
        'A state is a complete snapshot of everything our system remembers at one instant: whether the lamp is off or on, and how many times the switch has been pressed.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'Suppose we describe our switch with a `struct` in Spock. Is this a valid `State`?',
      ],
      qCode: {
        look: 'editor',
        title: 'state.spock',
        text: `type Light = | Off | On

struct State {
    light: Light,
    presses: 0..=3,
}`,
      },
      choices: [
        {
          label: 'Yes — a struct with two typed fields: `light` and `presses`.',
          correct: true,
        },
        {
          label: 'No — `Light` must be a string like `"off"` or `"on"`.',
          hint: 'Spock intentionally has no `Str` type! Using an enum `| Off | On` makes typos like `"of"` impossible at compile time.',
        },
        {
          label: 'No — `0..=3` is a loop, not a type.',
          hint: 'In Spock, `0..=3` is a *bounded integer range* type: the integers `0`, `1`, `2`, and `3`.',
        },
      ],
      a: [
        '**Yes,**',
        'because `State` is a `struct` whose fields each have an explicit type: `light` can only be `Off` or `On`, and `presses` can only be `0`, `1`, `2`, or `3`.',
        'Notice something missing? There are no strings (`"off"`) anywhere. Spock has no string type on purpose: closed enums catch typos before the checker even runs.',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Look closely at those two dots and the equals sign in `0..=3`.',
        'How many integers live inside `0..=3`, and how many live inside `0..3`?',
      ],
      choices: [
        {
          label: '`0..=3` has 4 integers (`0, 1, 2, 3`); `0..3` has 3 (`0, 1, 2`).',
          correct: true,
        },
        {
          label: 'Both have 3 integers (`0, 1, 2`).',
          hint: 'Look at the `=` in `0..=3` — just like Rust, `..=` is inclusive at the top end, while `..` excludes the upper bound.',
        },
        {
          label: 'Both have 4 integers (`0, 1, 2, 3`).',
          hint: 'Half-open ranges `0..N` exclude `N`, which makes `0..JOBS` give you exactly `JOBS` items: `0` through `JOBS - 1`.',
        },
      ],
      a: [
        '**Four in `0..=3`, and three in `0..3`.**',
        '`0..=3` includes `3`. `0..3` stops just before `3`, which is handy whenever you have `const N: Int;` and want `N` numbered slots `0..N`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'With `light: Light` (2 choices) and `presses: 0..=3` (4 choices), how many possible `State` values can even exist in this tiny universe?',
      ],
      choices: [
        {
          label: '`8` states (`2 × 4`).',
          correct: true,
        },
        {
          label: '`6` states (`2 + 4`).',
          hint: 'Each choice of `light` (`Off` or `On`) can be paired with *every* choice of `presses` (`0`, `1`, `2`, or `3`), so we multiply.',
        },
        {
          label: 'Infinitely many.',
          hint: 'If `presses` had type `Int`, there would be billions — or unboundedly many in a proof. Because we wrote `0..=3`, the box is tiny and finite.',
        },
      ],
      a: [
        '**8 possible states** (`2 × 4`).',
        'And notice: we did not have to write a single `TypeOK` invariant by hand. In untyped TLA+, you start every spec by writing `TypeOK == light \\in {"off", "on"} /\\ presses \\in 0..3`. In Spock, the types *are* `TypeOK`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'Wait — what happens if our switch forgets to stop at `3` and tries to set `presses` to `4`?',
      ],
      qCode: {
        look: 'editor',
        title: 'switch_bug.spock',
        text: SWITCH_BUG,
      },
      choices: [
        {
          label: 'Spock catches it immediately and prints `invariant State.presses: 0..=3 is violated`.',
          correct: true,
        },
        {
          label: '`presses` quietly wraps around back to `0`.',
          hint: 'Never! Silent wrap-around hides real bugs. Spock checks every range bound on every reachable state.',
        },
        {
          label: 'Spock widens the field to `Int` so the check can keep going.',
          hint: 'No — the range you declared is a promise. Breaking it is an invariant violation.',
        },
      ],
      a: [
        '**Spock catches it and prints the exact 5-state path that broke `State.presses: 0..=3`.**',
        'Every range inside a `State` field — even nested inside a set, map, or enum — is checked automatically on every step.',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check switch_bug.spock',
        text: `$ spock check switch_bug.spock --no-cache
error: invariant State.presses: 0..=3 is violated
 --> switch_bug.spock:7:5
  |
7 |     presses: 0..=3,
  |     ^^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::init
       light = Off
       presses = 0
  2  State::press
       light = On
       presses = 1
  3  State::press
       light = Off
       presses = 2
  4  State::press
       light = On
       presses = 3
  5  State::press
       light = Off
       presses = 4
switch: 5 distinct states, depth 5 (5 generated in 0.00 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Suppose we fix `press` by adding `require self.presses < 3;` so it refuses to press a fourth time, and we tell the model `terminal = State::worn_out;` (where `worn_out` checks `self.presses == 3`).',
        'Now how many distinct states are *reachable* from `State::init`?',
      ],
      choices: [
        {
          label: '`4` distinct states — not all 8!',
          correct: true,
        },
        {
          label: '`8` distinct states, because `2 × 4 = 8`.',
          hint: 'Careful! Can you ever reach `State { light: On, presses: 0 }`? No — the lamp starts `Off` at `0`, flips to `On` at `1`, `Off` at `2`, `On` at `3`!',
        },
        {
          label: '`3` distinct states, because `press` runs 3 times.',
          hint: 'Don’t forget the starting state (`presses = 0`)! Starting state plus 3 presses makes 4 states.',
        },
      ],
      a: [
        '**4 distinct states!**',
        'Even though 8 states fit inside the *type* `State`, only 4 of them are *reachable*: `(Off, 0) → (On, 1) → (Off, 2) → (On, 3)`.',
        'That distinction — *all type-valid states* versus *reachable states* — will come back in Chapter 6 when we prove things for infinity!',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check switch_ok.spock',
        text: `$ spock check switch_ok.spock --no-cache
switch: ok, 4 distinct states, depth 4 (4 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'Now let’s upgrade our lamp with a dimmer: when it’s on, it also has a brightness `Level` from `1` to `3`. When it’s off, there is no brightness at all.',
        'Which type expresses that shape honestly?',
      ],
      choices: [
        {
          label: '`type Lamp = | Off | On(Level)`',
          correct: true,
        },
        {
          label: '`struct Lamp { is_on: Bool, level: 0..=3 }`',
          hint: 'That *works*, but it allows impossible states like `is_on: false, level: 3` or `is_on: true, level: 0`. Can we make illegal states unrepresentable?',
        },
        {
          label: '`type Lamp = Int;`',
          hint: 'Now `Lamp` could be `-42` or `999999`! We want the type to say *exactly* what exists.',
        },
      ],
      a: [
        '**`type Lamp = | Off | On(Level)`.**',
        'An enum variant can carry a payload! `Off` carries nothing, and `On(level)` carries a `Level` (`1..=3`). It is literally impossible to have a brightness while the lamp is off.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'What if we have a handful of biscuit tins, or servers, or workers — say `w1`, `w2`, and `w3` — and we don’t want to hard-code how many there are inside our spec?',
        'How do we declare an abstract finite set of names in Spock?',
      ],
      qCode: {
        look: 'editor',
        title: 'atoms.spock',
        text: `type Worker;

model small {
    type Worker = {w1, w2};
    ...
}`,
      },
      choices: [
        {
          label: 'Write `type Worker;` in the spec, and list its atoms `{w1, w2}` in the `model`.',
          correct: true,
        },
        {
          label: 'Write `type Worker = | w1 | w2;` directly in the spec.',
          hint: 'If you hard-code `w1` and `w2` as an enum, you cannot test a 3-worker model or prove a theorem for *all* `N` workers without editing the spec.',
        },
        {
          label: 'Use `Int` for workers and assume `1` and `2` exist.',
          hint: 'Integers have `<`, `+`, and arithmetic that workers don’t have. Atoms only compare for `==` and `!=`!',
        },
      ],
      a: [
        '**Declare `type Worker;` in the spec, and bind `type Worker = {w1, w2};` in each `model`.**',
        'Values of `Worker` are *atoms*. You cannot add two workers together or ask whether `w1 < w2`; the only thing you can ask about two atoms is whether they are equal (`==` or `!=`).',
        'Later, when we write an unbounded proof, we will simply leave `type Worker;` unbound — and prove our protocol for *every* number of workers at once.',
      ],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: [
        'Look at `lamp.spock` below. Notice there are *two* `model` blocks at the bottom: `lamp` and `glare`, and `glare` starts with `..lamp;`.',
        'What does `..lamp;` mean, and what happens when we run `spock check lamp.spock --model glare`?',
      ],
      qCode: {
        look: 'editor',
        title: 'lamp.spock',
        text: LAMP_SPEC,
      },
      choices: [
        {
          label: '`glare` inherits everything from `lamp`, adds `not_too_bright`, and fails at step 2 when `switch_on(3)` runs.',
          correct: true,
        },
        {
          label: '`glare` passes, because `lamp` already passed with 17 distinct states.',
          hint: '`lamp` had no `invariants` list, so `On(3)` was fine there. `glare` adds `invariants = [State::not_too_bright]`!',
        },
        {
          label: '`..lamp;` is a syntax error — models cannot share settings.',
          hint: 'Model inheritance (`..base;`) is built right into Spock! Put it first in a model to inherit all settings and override only what changes.',
        },
      ],
      a: [
        '**`glare` inherits all of `lamp`’s settings, adds `not_too_bright`, and fails in 2 states!**',
        'At step 2, `State::switch_on(3)` sets `lamp = On(3)`, which breaks `self.lamp != On(3)`. Model inheritance (`..lamp;`) lets you keep healthy models, strict models, and deliberate bug models side by side in one file.',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check lamp.spock',
        text: `$ spock check lamp.spock --model lamp --no-cache
lamp: ok, 17 distinct states, depth 9 (25 generated in 0.00 s) 🖖

$ spock check lamp.spock --model glare --no-cache
error: invariant State::not_too_bright is violated
  --> lamp.spock:34:8
   |
34 |     fn not_too_bright(self) -> Bool {
   |        ^^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 2 states:
  1  State::init
       lamp = Off
       flips = 0
  2  State::switch_on(3)
       lamp = On(3)
       flips = 1
glare: 4 distinct states, depth 2 (4 generated in 0.00 s)`,
      },
    },
    {
      kind: 'law',
      title: 'The First Law of State',
      body: [
        'A state is a finite, typed snapshot of everything that matters right now.',
        'Give every field its narrowest honest type — enums instead of strings, ranges instead of raw integers, atoms instead of hard-coded IDs — and the checker enforces `TypeOK` on every single step for free.',
      ],
    },
  ],
  files: [
    { filename: 'switch_bug.spock', content: SWITCH_BUG },
    { filename: 'switch_ok.spock', content: SWITCH_OK },
    { filename: 'lamp.spock', content: LAMP_SPEC },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'switch_bug.spock',
      expectExit: 12,
      expectContains: [
        'invariant State.presses: 0..=3 is violated',
        '5 distinct states, depth 5 (5 generated',
      ],
    },
    {
      command: 'check',
      specFile: 'switch_ok.spock',
      expectExit: 0,
      expectContains: ['switch: ok, 4 distinct states, depth 4 (4 generated'],
    },
    {
      command: 'check',
      specFile: 'lamp.spock',
      model: 'lamp',
      expectExit: 0,
      expectContains: ['lamp: ok, 17 distinct states, depth 9 (25 generated'],
    },
    {
      command: 'check',
      specFile: 'lamp.spock',
      model: 'glare',
      expectExit: 12,
      expectContains: [
        'invariant State::not_too_bright is violated',
        'State::switch_on(3)',
        '4 distinct states, depth 2 (4 generated',
      ],
    },
  ],
};
