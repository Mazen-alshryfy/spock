import type { Chapter } from '../types.ts';

const SWITCH_BUG = `// A desk lamp that remembers how often its switch was pressed.

type Light = | Off | On

struct DeskLamp {
    light: Light,
    presses: 0..=3,
}

impl DeskLamp {
    action init() -> DeskLamp {
        DeskLamp { light: Off, presses: 0 }
    }

    action press(self) -> DeskLamp {
        let light = match self.light { Off => On, On => Off };
        Self { ..self, light, presses: self.presses + 1 }
    }

    action next(self) -> DeskLamp {
        self.press()
    }
}

model switch {
    init = DeskLamp::init;
    next = DeskLamp::next;
}`;

const SWITCH_OK = `// The same desk lamp, stopping neatly after its third press.

type Light = | Off | On

struct DeskLamp {
    light: Light,
    presses: 0..=3,
}

impl DeskLamp {
    action init() -> DeskLamp {
        DeskLamp { light: Off, presses: 0 }
    }

    action press(self) -> DeskLamp {
        require self.presses < 3;
        let light = match self.light { Off => On, On => Off };
        Self { ..self, light, presses: self.presses + 1 }
    }

    fn worn_out(self) -> Bool {
        self.presses == 3
    }

    action next(self) -> DeskLamp {
        self.press()
    }
}

model switch {
    init = DeskLamp::init;
    next = DeskLamp::next;
    terminal = DeskLamp::worn_out;
}`;

const LAMP_SPEC = `// A desk lamp with a three-level dimmer.

type Level = 1..=3;

type Lamp = | Off | On(Level)

struct Desk {
    lamp: Lamp,
    flips: 0..=4,
}

impl Desk {
    action init() -> Desk {
        Desk { lamp: Off, flips: 0 }
    }

    action switch_on(self, level: Level) -> Desk {
        require self.lamp == Off && self.flips < 4;
        Self { ..self, lamp: On(level), flips: self.flips + 1 }
    }

    action switch_off(self) -> Desk {
        require self.lamp != Off;
        Self { ..self, lamp: Off }
    }

    action next(self) -> Desk {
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
    init = Desk::init;
    next = Desk::next;
    deadlock = false;
}

model glare {
    ..lamp;
    invariants = [Desk::not_too_bright];
}`;

export const ch1: Chapter = {
  number: 1,
  slug: '1-lamps-and-boxes',
  title: 'Lamps, Boxes, and Biscuits',
  subtitle: 'values, types, ranges, enums, structs, atoms, and states',
  summary:
    'Start from zero: meet values, Booleans, integers, bounded ranges, enums, structs, atoms, and states — one tiny frame at a time.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: ['Is it true that this is a `Bool`?', '`true`'],
      a: ['Yes,', 'because `true` is one of the two truth values.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Is it true that this is a `Bool`?', '`false`'],
      a: ['Yes,', 'it is the other one. There are no others.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Is it true that this is a `Bool`?', '`3`'],
      a: ['No,', 'because `3` is an `Int` — a whole number, not a truth value.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Is `-7` an `Int`?'],
      a: ['Yes,', 'whole numbers can be negative, zero, or positive.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Is `0` in `0..=3`?'],
      a: ['Yes,', 'because `0..=3` begins at `0` and holds `0`, `1`, `2`, and `3`.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Is `3` in `0..=3`?'],
      a: ['Yes,', 'the `=` in `..=` includes the upper bound `3`.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['Is `3` in `0..3`?'],
      a: ['No,', 'without `=`, `0..3` stops right before `3`. It holds only `0`, `1`, and `2`.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Is `4` in `0..=3`?'],
      a: ['No,', 'because `4` is outside `0..=3`. It does not fit in the box.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: [
        'We can give a range a name with the keyword `type`:',
        '`type Level = 1..=3;`',
        'Is `2` a `Level`?',
      ],
      a: ['Yes,', 'and `1` and `3` are the only other values of `Level`.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: [
        'Now suppose we want to talk about a desk lamp that is either off or on.',
        'Could we use strings like `"off"` and `"on"`?',
      ],
      a: [
        'No,',
        'Typed TLA has no string type at all. Strings let typos like `"of"` or `"ON"` sneak into a specification.',
        'Instead, we list the exact named cases with `|` — an **enum**:',
      ],
      aCode: {
        look: 'editor',
        text: `type Light = | Off | On`,
      },
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['Given `type Light = | Off | On`, is `Off` a `Light`?'],
      a: ['Yes,', 'and `On` is the only other `Light`.'],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['What if a dimmer lamp only has a brightness `Level` *when it is on*?'],
      a: [
        'Then the `On` case carries a `Level` inside parentheses:',
        'Notice that `Off` carries nothing, while `On(2)` carries a `Level`. You cannot even write down a brightness while the lamp is off.',
      ],
      aCode: {
        look: 'editor',
        text: `type Lamp = | Off | On(Level)`,
      },
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['Is `On(0)` a `Lamp`?'],
      a: ['No,', 'because `Level` is `1..=3`, and `0` is not in `1..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: [
        'Now look at the lamp on your desk. Suppose we want to remember **two** things about it at once: whether it is `Off` or `On`, and how many times the switch has been pressed (`0..=3`).',
        'Can a single `Light` remember both?',
      ],
      a: ['No,', 'a `Light` only remembers `Off` or `On`.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Can a single `0..=3` remember both?'],
      a: ['No,', 'a `0..=3` only remembers a number from `0` to `3`.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: [
        'Then how do we glue two pieces of information together into one box, with a label on each compartment?',
      ],
      a: [
        'With a `struct`:',
        'Think of a `struct` as a box with labeled compartments. This box is called `DeskLamp`.',
      ],
      aCode: {
        look: 'editor',
        text: `struct DeskLamp {
    light: Light,
    presses: 0..=3,
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['What are `light` and `presses` inside `DeskLamp`?'],
      a: [
        'They are the **fields** of `DeskLamp`.',
        'Each field writes its label on the left of `:`, and the type of value allowed in that compartment on the right.',
      ],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['How do we make one `DeskLamp` value — say, off with zero presses?'],
      a: [
        'Write the struct’s name followed by `{ ... }`, filling every compartment:',
        '`DeskLamp { light: Off, presses: 0 }`',
      ],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['Is `DeskLamp { light: On, presses: 2 }` a valid `DeskLamp`?'],
      a: ['Yes,', 'because `On` is a `Light` and `2` is in `0..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['Is `DeskLamp { light: Off }` a valid `DeskLamp`?'],
      a: [
        'No,',
        'because it left out `presses`. Every field of a `struct` must be given a value.',
      ],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['Is `DeskLamp { light: Off, presses: 4 }` a valid `DeskLamp`?'],
      a: [
        'No,',
        'because `presses` has type `0..=3`, and `4` falls outside `0..=3`. A value that breaks any field’s type or range is never allowed.',
      ],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: [
        'Suppose `d` is `DeskLamp { light: On, presses: 2 }`.',
        'How do we read just one compartment out of `d`?',
      ],
      a: [
        'With a dot: `d.light` is `On`, and `d.presses` is `2`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['How many distinct values fit inside `DeskLamp`?'],
      a: [
        'Eight (`2 × 4`).',
        '`Off` with `0, 1, 2, 3`, and `On` with `0, 1, 2, 3`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: [
        'If `DeskLamp { light: Off, presses: 0 }` holds everything our little world remembers at one instant, what do we call that snapshot?',
      ],
      a: [
        'A **state**.',
        'Any `struct` can be the state of a system — whether you name it `DeskLamp`, `Kitchen`, or `State`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: [
        'One more kind of type before we move! What if we want a set of workers — or servers, or biscuit tins — *without* hard-coding how many there are?',
      ],
      qCode: {
        look: 'editor',
        text: `type Worker;`,
      },
      a: [
        'Notice the semicolon right after `Worker` — no `=`, no cases.',
        'That declares an abstract **atom sort**. Its values are just distinct names (like `w1`, `w2`, `w3`) chosen later.',
      ],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['What is the only question you can ask about two atoms `w1` and `w2`?'],
      a: [
        'Whether they are the same: `w1 == w2` or `w1 != w2`.',
        'You cannot write `w1 + w2` or `w1 < w2`. Workers are identities, not numbers.',
      ],
    },
    {
      kind: 'law',
      title: 'The First Law of State',
      body: [
        'A state is a typed snapshot of everything the system remembers right now.',
        'Give every field its narrowest honest type — enums instead of strings, ranges instead of raw integers, atoms instead of hard-coded IDs — so illegal shapes cannot even be written down.',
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
        'invariant DeskLamp.presses: 0..=3 is violated',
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
        'invariant Desk::not_too_bright is violated',
        'Desk::switch_on(3)',
        '4 distinct states, depth 2 (4 generated',
      ],
    },
  ],
};
