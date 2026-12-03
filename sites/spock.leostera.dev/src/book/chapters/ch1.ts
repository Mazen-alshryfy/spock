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
  subtitle: 'values, types, shapes, sizes, enums, structs, atoms, and states',
  summary:
    'Start from zero: values and types, bounded ranges, OR-types (enums), AND-types (structs), how to count the size of a type, atoms, and states.',
  blocks: [
    // --- Part 1: Values, Bool, Int, Ranges ---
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
      a: ['Yes,', 'it is the other one.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Are there any other values of type `Bool`?'],
      a: ['No,', '`Bool` has size `2`: only `true` and `false`.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Is it true that this is a `Bool`?', '`3`'],
      a: ['No,', 'because `3` is an `Int` — a whole number, not a truth value.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Is `-7` an `Int`?'],
      a: ['Yes,', 'whole numbers can be negative, zero, or positive.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Can we ask `3 == 3`?'],
      a: ['Yes,', 'and the answer is `true`, because both sides are `Int` and have the same value.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['Can we ask `true == 1`?'],
      a: [
        'No,',
        'because `true` is a `Bool` and `1` is an `Int`. You can only compare two values when they have the same type.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Values',
      body: [
        'Every value has a type.',
        'Two values can only be compared when they share the same type.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Is `0` in `0..=3`?'],
      a: ['Yes,', 'because `0..=3` is a bounded range starting at `0`.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['Is `3` in `0..=3`?'],
      a: ['Yes,', 'the `=` in `..=` includes the upper bound `3`.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Is `4` in `0..=3`?'],
      a: ['No,', 'because `4` is larger than `3`. It does not fit in `0..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['What is the size of `0..=3`?'],
      a: ['`4`: `0`, `1`, `2`, and `3`.'],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Is `3` in `0..3`?'],
      a: ['No,', 'without `=`, `0..3` stops just before `3`.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['What is the size of `0..3`?'],
      a: ['`3`: only `0`, `1`, and `2`.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['Can we give a type a name?'],
      a: ['Yes,', 'using the keyword `type`:'],
      aCode: {
        look: 'editor',
        text: `type Level = 1..=3;`,
      },
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Is `2` a `Level`?'],
      a: ['Yes,', 'because `2` is in `1..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Is `0` a `Level`?'],
      a: ['No,', 'because `Level` starts at `1`.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['What is the size of `Level`?'],
      a: ['`3`: `1`, `2`, and `3`.'],
    },

    // --- Part 2: Or-Types (Enums) and Addition ---
    {
      kind: 'qa',
      id: 'f18',
      q: ['Could we use strings like `"off"` and `"on"` for a lamp?'],
      a: [
        'No,',
        'there is no string type here. Strings let typos like `"of"` or `"ON"` slip right past.',
      ],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['Then how do we make a type whose values are just `Off` or `On`?'],
      a: ['With `|` to list the named cases — an **enum**:'],
      aCode: {
        look: 'editor',
        text: `type Light = | Off | On`,
      },
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['Is `Off` a `Light`?'],
      a: ['Yes,', 'and `On` is the only other `Light`.'],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['Can a `Light` be `Off` and `On` at the same time?'],
      a: ['No,', 'it is `Off` **or** `On` — never both. That is why we call an enum an **or-type**.'],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['What is the size of `Light`?'],
      a: ['`2`: `1` for `Off`, plus `1` for `On`.'],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['What is the size of `Biscuit`?'],
      qCode: {
        look: 'editor',
        text: `type Biscuit =
    | Digestive
    | Hobnob
    | Shortbread`,
      },
      a: ['`3`: `Digestive`, `Hobnob`, or `Shortbread`.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['Can one case of an enum carry another value inside it — like a brightness `Level` when a lamp is on?'],
      a: [
        'Yes,',
        'put the type in parentheses right after the case name:',
        '`Off` carries nothing, while `On(2)` carries a `Level`.',
      ],
      aCode: {
        look: 'editor',
        text: `type Lamp = | Off | On(Level)`,
      },
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['Is `On(2)` a `Lamp`?'],
      a: ['Yes,', 'because `2` is a `Level`.'],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['Is `On(0)` a `Lamp`?'],
      a: ['No,', 'because `Level` is `1..=3`, and `0` is not in `1..=3`.'],
    },
    {
      kind: 'law',
      title: 'The Law of Or-Types',
      body: [
        'An enum holds one case **or** another — never more than one at the same time.',
      ],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['How many `Lamp` values are `Off`?'],
      a: ['`1`: just `Off`.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['How many `Lamp` values have the shape `On(Level)`?'],
      a: ['`3`: `On(1)`, `On(2)`, and `On(3)` — one for each value of `Level`.'],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['So what is the size of `Lamp`?'],
      a: ['`1 + 3 = 4`.', 'Because a `Lamp` is `Off` **or** `On(Level)`, we **add** the sizes of its cases.'],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['What is the size of `Snack`?'],
      qCode: {
        look: 'editor',
        text: `type Snack =
    | Empty
    | Crumb(Biscuit)
    | Tea(Level)`,
      },
      a: [
        '`1 + 3 + 3 = 7`.',
        '`1` for `Empty`, plus `3` for `Crumb(Biscuit)`, plus `3` for `Tea(Level)`.',
      ],
    },
    {
      kind: 'law',
      title: 'The First Rule of Type Sizes',
      body: [
        'The size of an or-type (an enum) is the **sum** of the sizes of its cases.',
      ],
    },

    // --- Part 3: And-Types (Structs) and Multiplication ---
    {
      kind: 'qa',
      id: 'f31',
      q: ['Can a single `Light` remember both whether a lamp is on and how many times (`0..=3`) it was pressed?'],
      a: ['No,', 'a `Light` only remembers `Off` or `On`.'],
    },
    {
      kind: 'qa',
      id: 'f32',
      q: ['Can a single `0..=3` remember both?'],
      a: ['No,', 'a `0..=3` only remembers a number from `0` to `3`.'],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['Can an enum hold both a `Light` and a `0..=3` at the same time?'],
      a: [
        'No,',
        'an enum holds one case **or** the other, never both together.',
      ],
    },
    {
      kind: 'qa',
      id: 'f34',
      q: ['Can we make a box that holds a `Light` **and** a `0..=3` at the same time, each with its own label?'],
      a: [
        'Yes,',
        'with a `struct`:',
        'Think of `DeskLamp` as a box with two labeled compartments.',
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
      id: 'f35',
      q: ['What are `light` and `presses` inside `struct DeskLamp`?'],
      a: [
        'They are the **fields** of `DeskLamp`.',
        'Each field writes its name on the left of `:`, and the type of value allowed in that compartment on the right.',
      ],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['How do we make one `DeskLamp` value — off, with zero presses?'],
      a: [
        'Write the struct’s name and give a value to every field inside `{ ... }`:',
        '`DeskLamp { light: Off, presses: 0 }`',
      ],
    },
    {
      kind: 'qa',
      id: 'f37',
      q: ['Is `DeskLamp { light: On, presses: 2 }` a valid `DeskLamp`?'],
      a: ['Yes,', 'because `On` is a `Light` and `2` is in `0..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['Is `DeskLamp { light: Off }` a valid `DeskLamp`?'],
      a: ['No,', 'because it left out `presses`. Every field of a `struct` must be filled.'],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['Is `DeskLamp { light: Off, presses: 4 }` a valid `DeskLamp`?'],
      a: [
        'No,',
        'because `presses` has type `0..=3`, and `4` falls outside `0..=3`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: [
        'If `d` is `DeskLamp { light: On, presses: 2 }`, how do we read its `light` field?',
      ],
      a: ['Write `d.light`, which is `On`.', 'In the same way, `d.presses` is `2`. A dot reads one field out of a `struct`.'],
    },
    {
      kind: 'law',
      title: 'The Law of And-Types',
      body: [
        'A struct holds one field **and** another — every field must be filled.',
      ],
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['How many `DeskLamp` values have `light: Off`?'],
      a: [
        '`4`:',
        '`DeskLamp { light: Off, presses: 0 }`',
        '`DeskLamp { light: Off, presses: 1 }`',
        '`DeskLamp { light: Off, presses: 2 }`',
        '`DeskLamp { light: Off, presses: 3 }`',
      ],
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['How many `DeskLamp` values have `light: On`?'],
      a: [
        '`4` more:',
        '`DeskLamp { light: On, presses: 0 }` through `DeskLamp { light: On, presses: 3 }`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f43',
      q: ['So what is the size of `DeskLamp`?'],
      a: [
        '`4 + 4 = 2 × 4 = 8`.',
        'Each of the `2` choices of `light` pairs with all `4` choices of `presses`. Because a `struct` holds one field **and** another, its size **multiplies**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f44',
      q: ['How many `TeaTray` values have `biscuit: Digestive`?'],
      qCode: {
        look: 'editor',
        text: `struct TeaTray {
    biscuit: Biscuit,
    tea: Level,
}`,
      },
      a: ['`3`: one for `tea: 1`, one for `tea: 2`, and one for `tea: 3`.'],
    },
    {
      kind: 'qa',
      id: 'f45',
      q: ['What is the size of `TeaTray`?'],
      a: ['`3 × 3 = 9`.', 'Three biscuits, times three tea levels.'],
    },
    {
      kind: 'qa',
      id: 'f46',
      q: ['What is the size of `Desk`?'],
      qCode: {
        look: 'editor',
        text: `struct Desk {
    lamp: Lamp,
    flips: 0..=4,
}`,
      },
      a: [
        '`20`.',
        '`Lamp` is an or-type of size `1 + 3 = 4`. `0..=4` has size `5`. Because `Desk` is an and-type, its size is `4 × 5 = 20`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f47',
      q: ['If we add `dusty: Bool` to `Desk`, what is the new size of `Desk`?'],
      a: [
        '`20 × 2 = 40`.',
        'Every extra field multiplies the size of the whole box. Keeping each field small keeps the whole world small.',
      ],
    },
    {
      kind: 'law',
      title: 'The Second Rule of Type Sizes',
      body: [
        'The size of an and-type (a struct) is the **product** of the sizes of its fields.',
      ],
    },

    // --- Part 4: Atoms ---
    {
      kind: 'qa',
      id: 'f48',
      q: ['Can we declare a type of distinct names — like workers or servers — without listing how many there are yet?'],
      a: [
        'Yes,',
        'write `type Worker;` with a semicolon and no `=`:',
        'That declares an **atom sort**. Its values are distinct names (such as `w1`, `w2`, `w3`) chosen later.',
      ],
      aCode: {
        look: 'editor',
        text: `type Worker;`,
      },
    },
    {
      kind: 'qa',
      id: 'f49',
      q: ['If `w1` and `w2` are two distinct values of `Worker`, can we ask `w1 == w2`?'],
      a: ['Yes,', 'and the answer is `false`.'],
    },
    {
      kind: 'qa',
      id: 'f50',
      q: ['Can we ask `w1 == w1`?'],
      a: ['Yes,', 'and the answer is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f51',
      q: ['Can we ask `w1 != w2`?'],
      a: ['Yes,', 'and the answer is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f52',
      q: ['Can we ask `w1 + w2`?'],
      a: ['No,', 'because workers are not numbers — you cannot add two workers together.'],
    },
    {
      kind: 'qa',
      id: 'f53',
      q: ['Can we ask `w1 < w2`?'],
      a: ['No,', 'because atoms have no order. One worker is not smaller than another.'],
    },
    {
      kind: 'qa',
      id: 'f54',
      q: ['Can we ask `w1 == 1`?'],
      a: [
        'No,',
        'by the Law of Values: `w1` is a `Worker` and `1` is an `Int`, so they cannot be compared.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Atoms',
      body: [
        'An atom is a pure identity with no inner structure and no order.',
        'Two atoms of the same sort can only be tested for equality (`==`) or difference (`!=`).',
      ],
    },

    // --- Part 5: States ---
    {
      kind: 'qa',
      id: 'f55',
      q: [
        'When a `struct` value like `DeskLamp { light: Off, presses: 0 }` holds everything a system remembers at one instant, what do we call it?',
      ],
      a: [
        'A **state**.',
        'Any `struct` can be the state of a system — whether you call it `DeskLamp`, `TeaTray`, `Desk`, or `State`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of State',
      body: [
        'A state is a typed snapshot of everything a system remembers right now.',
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
