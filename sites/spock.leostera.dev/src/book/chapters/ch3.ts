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

const SWITCH_DEADLOCK = `// A desk lamp that stops after 3 presses, without declaring valid terminal states.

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

    action next(self) -> DeskLamp {
        self.press()
    }
}

model switch {
    init = DeskLamp::init;
    next = DeskLamp::next;
}`;

export const ch3: Chapter = {
  number: 3,
  slug: '3-jugs-and-dead-ends',
  title: 'Jugs, Breadcrumbs, and Dead Ends',
  subtitle: 'reachability, fn, if, ==>, invariants, BFS, counterexamples, and deadlocks',
  summary:
    'Separate type-valid states from reachable states, learn pure functions and implication, solve the water-jug puzzle by breaking an invariant with BFS, and distinguish valid completion from deadlocks.',
  blocks: [
    // --- Part 1: Reachability ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['In Chapter 1, what was the size of `DeskLamp { light: Light, presses: 0..=3 }`?'],
      a: ['`8` (`2 × 4`).'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Starting from `DeskLamp::init` (`(Off, 0)`) and taking `press`, can we reach `(On, 1)`?'],
      a: ['Yes,', 'in `1` step.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Can we reach `(Off, 2)` and `(On, 3)`?'],
      a: ['Yes,', 'in `2` and `3` steps.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Can we ever reach `(On, 0)`?'],
      a: ['No,', 'because `init` starts `Off`, and `press` always increases `presses` by `1`.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Can we ever reach `(Off, 1)`, `(On, 2)`, or `(Off, 3)`?'],
      a: [
        'No,',
        'even though `8` values fit inside the type `DeskLamp`, only `4` of them are **reachable**.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Reachability',
      body: [
        'Types draw the box of every legal snapshot; `init` and `next` carve out the smaller island of **reachable states**.',
      ],
    },

    // --- Part 2: Pure Functions (fn) & if/else ---
    {
      kind: 'qa',
      id: 'f6',
      q: ['Can we write a pure calculation that never forks and always returns one value?'],
      a: ['Yes,', 'with `fn` instead of `action`:'],
      aCode: {
        look: 'editor',
        text: `fn min(a: Int, b: Int) -> Int {
    if a < b { a } else { b }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['What is `min(3, 5)`?'],
      a: ['`3`,', 'because `3 < 5` is `true`, so `if` evaluates the first branch.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['What is `min(8, 5)`?'],
      a: ['`5`,', 'because `8 < 5` is `false`, so `if` evaluates the `else` branch.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['What is `min(4, 4)`?'],
      a: ['`4`.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Can a `fn` use `require` or `any` to fork into multiple next states?'],
      a: ['No,', 'forking belongs strictly to `action`. A `fn` always produces one single value.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Functions',
      body: [
        'A `fn` is pure and deterministic — given the same inputs, it always returns one value.',
      ],
    },

    // --- Part 3: Implication (==>) ---
    {
      kind: 'qa',
      id: 'f11',
      q: ['How do we write *"if `A`, then `B`"* as a `Bool` expression?'],
      a: ['With the implication arrow `==>`: `A ==> B`.'],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['What is `true ==> true`?'],
      a: ['`true`.', 'The condition held, and the promise held.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['What is `true ==> false`?'],
      a: ['`false`.', 'That is the **only** way an implication fails: the condition happened, and the promise broke.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['What is `false ==> true`?'],
      a: ['`true`.', 'When the condition on the left never happened, the promise was never broken.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['What is `false ==> false`?'],
      a: ['`true`,', 'for the exact same reason: a false condition on the left makes the implication immediately `true`.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: [
        'Test `self.presses == 0 ==> self.light == Off` on `DeskLamp { light: Off, presses: 0 }`.',
        'Is it `true` or `false`?',
      ],
      a: ['`true`,', 'because `true ==> true` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Test that same expression on `DeskLamp { light: On, presses: 1 }`. Is it `true` or `false`?'],
      a: ['`true`,', 'because `1 == 0` is `false`, and `false ==> false` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Test it on `DeskLamp { light: On, presses: 0 }`. Is it `true` or `false`?'],
      a: ['`false`,', 'because `true ==> false` is `false`.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Implication',
      body: [
        '`A ==> B` is `false` only when `A` is `true` and `B` is `false`.',
      ],
    },

    // --- Part 4: Invariants & Counterexamples ---
    {
      kind: 'qa',
      id: 'f19',
      q: ['What do we call a `fn(self) -> Bool` that must return `true` on **every reachable state**?'],
      a: ['An **invariant**.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['Does `self.presses == 0 ==> self.light == Off` hold as an invariant of `DeskLamp`?'],
      a: [
        'Yes,',
        'even though it is `false` on `(On, 0)`, remember `(On, 0)` is **unreachable**! On all `4` reachable states, it returns `true`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['What do we call a finite behavior from `init` whose last state makes an invariant return `false`?'],
      a: [
        'A **counterexample**.',
        'Just one counterexample refutes an invariant — like the 5-state behavior `init → look(p1) → look(p2) → grab(p1) → grab(p2)` refuted our two-step lock.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Invariants',
      body: [
        'An invariant is a promise about every reachable state; a single reachable state where it returns `false` refutes it.',
      ],
    },

    // --- Part 5: Water Jugs & Breadth-First Search ---
    {
      kind: 'qa',
      id: 'f22',
      q: [
        'Suppose you stand at a fountain with a 5-gallon jug (`big: 0..=5`) and a 3-gallon jug (`small: 0..=3`), both empty.',
        'By the Second Rule of Type Sizes, how many `(big, small)` states exist in total?',
      ],
      a: ['`6 × 4 = 24` states.'],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: [
        'You can fill either jug, empty either jug, or pour one into the other. You want **4 gallons** in `big`.',
        'Can we state that puzzle as an invariant?',
      ],
      a: [
        'Yes — turn it upside down:',
        'Claim that `big` can *never* equal `4`. Any counterexample to `not_solved` is a recipe that measures `4` gallons.',
      ],
      aCode: {
        look: 'editor',
        text: `fn not_solved(self) -> Bool {
    self.big != 4
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['Starting from `(big: 0, small: 0)`, what does `fill_big` produce?'],
      a: ['`(big: 5, small: 0)`.'],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['From `(big: 5, small: 0)`, what does `big_into_small` produce?'],
      qCode: {
        look: 'editor',
        text: `action big_into_small(self) -> State {
    let small = min(self.big + self.small, 3);
    State {
        big: self.big - (small - self.small),
        small,
    }
}`,
      },
      a: [
        '`(big: 2, small: 3)`.',
        '`min(5 + 0, 3)` is `3`, so `3` gallons leave `big` (`5 - 3 = 2`) and fill `small`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['From `(big: 2, small: 3)`, what does `empty_small` produce?'],
      a: ['`(big: 2, small: 0)`.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['From `(big: 2, small: 0)`, what does `big_into_small` produce?'],
      a: ['`(big: 0, small: 2)`.', '`min(2 + 0, 3)` is `2`, so all `2` gallons move from `big` into `small`.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['From `(big: 0, small: 2)`, what does `fill_big` produce?'],
      a: ['`(big: 5, small: 2)`.'],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['And from `(big: 5, small: 2)`, what does `big_into_small` produce?'],
      a: [
        '`(big: 4, small: 3)`.',
        '`small` only had room for `1` more gallon (`min(5 + 2, 3) = 3`), leaving `5 - 1 = 4` gallons in `big`! `not_solved` is now `false` — puzzle solved in `7` states.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['There is another solution starting with `fill_small` that takes `9` states instead of `7`. If we explore layer by layer — every state 1 step away, then 2 steps away, then 3 — which solution do we find first?'],
      a: [
        'Always the `7`-state one — a **shortest** counterexample.',
        'Exploring layer by layer is called **Breadth-First Search (BFS)**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['Can you fill `big`, empty `big`, fill `big`, empty `big` forever?'],
      a: ['Yes,', 'there are infinitely many looping behaviors.'],
    },
    {
      kind: 'qa',
      id: 'f32',
      q: ['Then why does BFS still finish after checking only `14` distinct states (`73` transitions generated)?'],
      a: [
        'Because BFS remembers every **distinct state** it has already visited.',
        'Whenever a step lands on an already-seen `(big, small)` pair, BFS skips exploring it again.',
      ],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['If a checker remembered only a 64-bit hash *fingerprint* instead of the exact state, what could happen?'],
      a: [
        'Two different states could collide on the same 64-bit hash, tricking the checker into skipping a branch that hides a bug. Remembering **exact** canonical states avoids hash collisions completely.',
      ],
    },
    {
      kind: 'rule',
      title: 'The First Rule of Checking',
      body: [
        'Breadth-first search explores reachable worlds layer by layer, so the first broken invariant it meets is always a shortest counterexample.',
      ],
    },

    // --- Part 6: Deadlocks & Terminal States ---
    {
      kind: 'qa',
      id: 'f34',
      q: ['Remember `DeskLamp` at `(On, 3)` where `require self.presses < 3;` disabled `press`? How many outgoing steps exist from `(On, 3)`?'],
      a: ['`0`.', 'A reachable state with zero outgoing steps is called a **deadlock**.'],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['Is a deadlock usually a bug?'],
      a: ['Yes,', 'in a lock or a distributed protocol, getting stuck with no possible move is usually a serious flaw.'],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['When a system *is* supposed to finish cleanly at `(On, 3)`, how do we allow stopping there without hiding accidental deadlocks elsewhere?'],
      a: [
        'Write a pure predicate `fn worn_out(self) -> Bool { self.presses == 3 }` and mark it as `terminal`.',
        'Then stopping at `presses == 3` passes, while getting stuck at `presses == 1` still reports a deadlock.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Deadlocks',
      body: [
        'A reachable state with zero outgoing steps is a deadlock, unless it is explicitly declared as a valid terminal state.',
      ],
    },
    {
      kind: 'interlude',
      heading: 'Now go get a biscuit and a mug of tea.',
      note: 'You already think in types, sizes, actions, behaviors, reachability, invariants, BFS, and deadlocks.',
      reserve: 'This space reserved for biscuit crumbs.',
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
