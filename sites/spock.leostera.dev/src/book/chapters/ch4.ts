import type { Chapter } from '../types.ts';

const POOL_SPEC = `// Workers take jobs from a pool: any job, or always the least one.

type Worker;

const JOBS: Int;
type Job = 0..JOBS;

struct State {
    todo: Set<Job>,
    doing: Map<Worker, Option<Job>>,
    done: Set<Job>,
}

impl State {
    action init() -> State {
        State { todo: 0..JOBS, doing: { w -> None for w: Worker }, done: {} }
    }

    action take_any(self, w: Worker) -> State {
        require self.doing[w] == None;
        let j = one_of(self.todo);
        Self { ..self, todo: self.todo - {j}, doing: self.doing.update(w, Some(j)) }
    }

    action take_least(self, w: Worker) -> State {
        require self.doing[w] == None && self.todo.len() > 0;
        let j = choose j in self.todo { true };
        Self { ..self, todo: self.todo - {j}, doing: self.doing.update(w, Some(j)) }
    }

    action finish(self, w: Worker) -> State {
        require let Some(j) = self.doing[w];
        Self { ..self, doing: self.doing.update(w, None), done: self.done | {j} }
    }

    action any_job(self) -> State {
        any w: Worker { any { self.take_any(w), self.finish(w) } }
    }

    action least_job(self) -> State {
        any w: Worker { any { self.take_least(w), self.finish(w) } }
    }

    fn no_job_lost(self) -> Bool {
        all j: Job {
            j in self.todo || j in self.done || any w: Worker { self.doing[w] == Some(j) }
        }
    }
}

model any_order {
    type Worker = {w1, w2};
    const JOBS = 3;
    init = State::init;
    next = State::any_job;
    invariants = [State::no_job_lost];
    deadlock = false;
}

model in_order {
    ..any_order;
    next = State::least_job;
}`;

const OOPS_SPEC = `// Two ways to ask a question that has no answer.

struct State {
    n: 0..=2,
    owner: Map<Int, Bool>,
}

impl State {
    action init() -> State {
        State { n: 0, owner: { 1 -> true } }
    }

    action next(self) -> State {
        require self.n < 2;
        Self { ..self, n: self.n + 1 }
    }

    fn average_is_small(self) -> Bool {
        10 / self.n < 20
    }

    fn two_is_owned(self) -> Bool {
        self.owner[2]
    }
}

model divide {
    init = State::init;
    next = State::next;
    invariants = [State::average_is_small];
    deadlock = false;
}

model lookup {
    ..divide;
    invariants = [State::two_is_owned];
}`;

const GUARDED_SPEC = `// Guard every partial operation on the left before running it.

struct State {
    n: 0..=2,
    owner: Map<Int, Bool>,
}

impl State {
    action init() -> State {
        State { n: 0, owner: { 1 -> true } }
    }

    action next(self) -> State {
        require self.n < 2;
        Self { ..self, n: self.n + 1 }
    }

    fn safe_average(self) -> Bool {
        self.n == 0 || 10 / self.n < 20
    }

    fn safe_owner(self) -> Bool {
        2 in self.owner.keys() ==> self.owner[2]
    }
}

model guarded {
    init = State::init;
    next = State::next;
    invariants = [State::safe_average, State::safe_owner];
    deadlock = false;
}`;

export const ch4: Chapter = {
  number: 4,
  slug: '4-pockets-and-pitfalls',
  title: 'Questions With No Answer',
  subtitle: 'Set, all, any, Option, Map, one_of, choose, and well-definedness (wd)',
  summary:
    'Meet finite sets, quantifiers, Option, maps, map sizes, one_of vs choose, and why Typed TLA treats division by zero, missing map keys, and empty choose as loud well-definedness errors.',
  blocks: [
    // --- Part 1: Finite Sets ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['Is `{0, 1, 2}` a `Set<Int>`?'],
      a: ['Yes,', 'braces around comma-separated values of the same type build a finite set.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Is `{1, 2, 1}` the same set as `{2, 1}`?'],
      a: ['Yes,', 'sets have no order and no duplicates.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Is `2 in {0, 1, 2}` true?'],
      a: ['Yes,', '`in` tests membership in a set.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Is `5 in {0, 1, 2}` true?'],
      a: ['No,', '`5` is not in `{0, 1, 2}`.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['What is `{0, 1, 2} - {1}`?'],
      a: ['`{0, 2}`.', '`-` is set difference. Notice `{1}` is a one-element set, not the bare integer `1`.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['What is `{0, 1} | {1, 2}`?'],
      a: ['`{0, 1, 2}`.', '`|` is set union.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['What is `{0, 1} & {1, 2}`?'],
      a: ['`{1}`.', '`&` is set intersection — only elements in both sets.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Is `{0, 1} <= {0, 1, 2}` true?'],
      a: ['Yes,', '`<=` means subset: every element on the left also lives on the right.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['What is `{0, 1, 2}.len()`, and what is `{}.len()`?'],
      a: ['`3` and `0`.', '`.len()` returns the number of elements in a set.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['What is `{ 1 + 1 }`?'],
      a: [
        'The one-element set `{2}` — not the integer `2`.',
        'Braces around one expression always make a singleton set. Use parentheses `(1 + 1)` to group expressions.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Sets',
      body: [
        'A set is an unordered collection of distinct values of one type: `in`, `|`, `&`, `-`, `<=`, and `.len()`.',
      ],
    },

    // --- Part 2: Quantifiers (all & any) ---
    {
      kind: 'qa',
      id: 'f11',
      q: ['Can we ask whether *every* element of a set satisfies a condition?'],
      a: ['Yes,', 'with `all`:'],
      aCode: {
        look: 'editor',
        text: `all x in {2, 4, 6} { x % 2 == 0 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Is `all x in {2, 4, 6} { x % 2 == 0 }` true?'],
      a: ['Yes,', 'every element in `{2, 4, 6}` is even.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['Is `all x in {2, 3, 4} { x % 2 == 0 }` true?'],
      a: ['No,', 'because `3` breaks `x % 2 == 0`.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['Is `all x in {} { x > 10 }` true?'],
      a: ['Yes,', 'because the empty set `{}` has no element that breaks `x > 10`.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Can we ask whether *at least one* element of a set satisfies a condition?'],
      a: ['Yes,', 'with `any`:', 'Inside a `Bool` expression, `any` means *"there exists"*.'],
      aCode: {
        look: 'editor',
        text: `any x in {1, 2, 5} { x % 2 == 0 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Is `any x in {1, 2, 5} { x % 2 == 0 }` true?'],
      a: ['Yes,', 'because `2` is even.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Is `any x in {1, 3, 5} { x % 2 == 0 }` true?'],
      a: ['No,', 'none of `1`, `3`, or `5` is even.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Is `any x in {} { x > 10 }` true?'],
      a: ['No,', 'because `{}` has no element at all.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Empty Quantifiers',
      body: [
        '`all` over an empty set is always `true`; `any` over an empty set is always `false`.',
      ],
    },

    // --- Part 3: Option & require let ---
    {
      kind: 'qa',
      id: 'f19',
      q: ['What built-in or-type represents *"either nothing, or one value of `T`"*?'],
      a: ['`Option<T>`, whose two cases are `None` and `Some(x)`.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['By the First Rule of Type Sizes, what is the size of `Option<Level>`?'],
      a: ['`1 + 3 = 4`: `None`, `Some(1)`, `Some(2)`, and `Some(3)`.'],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['Inside an action, can we guard on a value being `Some(j)` and bind `j` in one step?'],
      a: ['Yes,', 'with `require let`:'],
      aCode: {
        look: 'editor',
        text: `require let Some(j) = self.doing[w];`,
      },
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['If `self.doing[w]` is `None`, what does `require let Some(j) = self.doing[w];` do?'],
      a: ['It disables the action — zero next states, by the Rule of Guards.'],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['And if `self.doing[w]` is `Some(2)`, what does it do?'],
      a: ['It lets the action continue with `j` bound to `2`.'],
    },

    // --- Part 4: Maps & Third Rule of Type Sizes ---
    {
      kind: 'qa',
      id: 'f24',
      q: ['Suppose we have a set of workers (`type Worker;`) and want each worker to have its own `Option<Job>` slot — without writing `w1_job`, `w2_job`, `w3_job` as separate fields. What type gives every key a value?'],
      a: ['`Map<Worker, Option<Job>>`.'],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['How do we build a map that starts every worker `w` at `None`?'],
      a: ['With a map comprehension using `->` and `for`:'],
      aCode: {
        look: 'editor',
        text: `{ w -> None for w: Worker }`,
      },
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['If `m` is `{ w1 -> None, w2 -> Some(0) }`, what is `m[w2]`?'],
      a: ['`Some(0)`.', 'Brackets look up a key in a map.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['What is `m.keys()` for `{ w1 -> None, w2 -> Some(0) }`?'],
      a: ['`{w1, w2}` — the set of all keys currently in the map.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['How do we produce a new map identical to `m` except that `w1` now maps to `Some(2)`?'],
      a: ['`m.update(w1, Some(2))`.', 'By the Law of Immutability, `m` itself is never mutated; `.update` returns a brand-new map.'],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['How many total maps exist from `Bool` (`2` keys) to `Light` (`2` values)?'],
      a: [
        '`2 × 2 = 4`:',
        '`false` has `2` choices (`Off` or `On`), **and** `true` has `2` choices (`Off` or `On`).',
      ],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['How many total maps exist from `Light` (`2` keys) to `Biscuit` (`3` values)?'],
      a: ['`3 × 3 = 9` (`3²`).', 'Each key independently picks one of the `3` values.'],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['And how many total maps exist from `3` workers (`{w1, w2, w3}`) to `Light` (`2` values)?'],
      a: ['`2 × 2 × 2 = 8` (`2³`).', 'Notice how fast maps grow when you add keys — that is why small models with `2` or `3` atoms are so fast!'],
    },
    {
      kind: 'rule',
      title: 'The Third Rule of Type Sizes',
      body: [
        'A total map from `K` to `V` picks one `V` for every `K`, so its size is `|V|` multiplied by itself `|K|` times (`|V|^|K|`).',
      ],
    },

    // --- Part 5: one_of vs choose ---
    {
      kind: 'qa',
      id: 'f32',
      q: ['Inside an action, can a worker pick *any* job from `self.todo: Set<Job>` by forking on every element?'],
      a: ['Yes,', 'with `let j = one_of(self.todo);`.', 'When `self.todo` is `{0, 1, 2}`, the action forks into `3` branches: `j = 0`, `j = 1`, and `j = 2`.'],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['What does `one_of({})` produce?'],
      a: ['Zero branches — cleanly disabling that step, just like a false `require`.'],
    },
    {
      kind: 'qa',
      id: 'f34',
      q: ['What if instead of forking on every element, we want a pure expression that deterministically picks *one* element matching a predicate?'],
      a: ['Use `choose`:', '`choose` always returns the **least** element in canonical order that satisfies the predicate.'],
      aCode: {
        look: 'editor',
        text: `choose x in {3, 1, 2} { x > 1 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['What does `choose x in {3, 1, 2} { x > 1 }` return?'],
      a: ['`2`,', 'because both `2` and `3` satisfy `x > 1`, and `2` is the least of them.'],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['What does `choose x in {3, 1, 2} { true }` return?'],
      a: [
        '`1`,',
        'the least element of `{3, 1, 2}`. In a 2-worker, 3-job pool (`pool.spock`), `one_of` explores `44` distinct states while `choose` always picks the least job first and explores only `22` — half as many.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Choice',
      body: [
        '`one_of` forks nondeterministically across every element of a set; `choose` deterministically returns the single least matching element.',
      ],
    },

    // --- Part 6: Partiality & Well-Definedness (wd) ---
    {
      kind: 'qa',
      id: 'f37',
      q: ['What does `choose x in {} { true }` return?'],
      a: [
        'It has **no answer**.',
        'Unlike `one_of({})`, `choose` is a pure expression promising to return a value. When no element matches, the expression is **ill-defined** — a **well-definedness (`wd`) error**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['What is `10 / 2`?'],
      a: ['`5`.'],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['What is `10 / 0`?'],
      a: [
        'It has **no answer** — a `wd` error (`division by zero`).',
        'If a logic silently invented an arbitrary number for `x / 0`, absurd formulas like `x / 0 == x / 0` could sneak through as true. Typed TLA refuses that completely.',
      ],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['If `owner` is `{ 1 -> true }`, what is `owner[1]`?'],
      a: ['`true`.'],
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['And what is `owner[2]`?'],
      a: ['It has **no answer** — a `wd` error (`the key isn\'t in the map`), because `2` is not in `owner.keys()`.'],
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['How can we safely ask whether `10 / self.n < 20` when `self.n` might be `0`, or whether `self.owner[2]` is true when key `2` might be absent?'],
      a: [
        'Put the guard on the **left** of a short-circuiting operator (`||`, `&&`, or `==>`):',
        'Boolean operators evaluate strictly left to right. When `self.n == 0` is `true`, `10 / self.n` is never evaluated; when `2 in self.owner.keys()` is `false`, `self.owner[2]` is never touched.',
      ],
      aCode: {
        look: 'editor',
        text: `fn safe_average(self) -> Bool {
    self.n == 0 || 10 / self.n < 20
}

fn safe_owner(self) -> Bool {
    2 in self.owner.keys() ==> self.owner[2]
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f43',
      q: ['What if we swap the two sides and write `10 / self.n < 20 || self.n == 0`?'],
      a: ['When `self.n` is `0`, it is still a `wd` error — because left-to-right evaluation hits `10 / 0` before ever checking `self.n == 0`.'],
    },
    {
      kind: 'law',
      title: 'The Law of Well-Definedness',
      body: [
        'Never ask a question that has no answer.',
        'Guard every division, map lookup, sequence head, and `choose` on the left of a short-circuiting operator.',
      ],
    },
  ],
  files: [
    { filename: 'pool.spock', content: POOL_SPEC },
    { filename: 'oops.spock', content: OOPS_SPEC },
    { filename: 'guarded.spock', content: GUARDED_SPEC },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'pool.spock',
      model: 'any_order',
      expectExit: 0,
      expectContains: ['any_order: ok, 44 distinct states, depth 7 (97 generated'],
    },
    {
      command: 'check',
      specFile: 'pool.spock',
      model: 'in_order',
      expectExit: 0,
      expectContains: ['in_order: ok, 22 distinct states, depth 7 (37 generated'],
    },
    {
      command: 'check',
      specFile: 'oops.spock',
      model: 'divide',
      expectExit: 150,
      expectContains: ['division by zero'],
    },
    {
      command: 'check',
      specFile: 'oops.spock',
      model: 'lookup',
      expectExit: 150,
      expectContains: ["the key isn't in the map"],
    },
    {
      command: 'check',
      specFile: 'guarded.spock',
      expectExit: 0,
      expectContains: ['guarded: ok, 3 distinct states, depth 3 (3 generated'],
    },
  ],
};
