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
  subtitle: 'Set, Map, Option, require let, one_of, choose, and well-definedness (wd)',
  summary:
    'Meet finite sets, maps, Option, quantifiers, one_of, and deterministic choose one tiny step at a time — and learn why Typed TLA treats partial operations as loud well-definedness errors.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: ['Is `{0, 1, 2}` a `Set<Int>`?'],
      a: ['Yes,', 'braces around comma-separated values make a finite set.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['True or false?', '`2 in {0, 1, 2}`'],
      a: ['True,', '`in` asks whether a value is a member of a set.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['What is `{0, 1, 2} - {1}`?'],
      a: ['`{0, 2}`.', '`-` is set difference. Notice `{1}` is a one-element set, not the bare integer `1`.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['What is `{0, 1} | {1, 2}`?'],
      a: ['`{0, 1, 2}`.', '`|` is set union; duplicates disappear. (`&` is intersection, `<=` is subset, and `.len()` is size.)'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['True or false?', '`all x in {} { x > 10 }`'],
      a: ['True!', 'Because the empty set `{}` has *no* element that breaks `x > 10`.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['True or false?', '`any x in {} { x > 10 }`'],
      a: ['False,', 'because there is no element in `{}` at all.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'Now suppose a worker is either holding nothing, or holding one `Job`.',
        'What built-in type represents *"nothing, or one value of `T`"*?',
      ],
      a: ['`Option<T>` — its two cases are `None` and `Some(x)`.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'In an action, what does `require let Some(j) = self.doing[w];` do?',
      ],
      a: [
        'Two things in one line!',
        'If `self.doing[w]` is `None`, the action is **disabled** (zero next states). If it is `Some(0)`, the action continues with `j` bound to `0`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: [
        'How do we build a `Map<Worker, Option<Job>>` that assigns `None` to every worker?',
      ],
      a: [
        'With a map comprehension using `->` and `for`:',
        '`{ w -> None for w: Worker }`',
        'Read `m[w]` to look up worker `w`’s entry, `m.keys()` for the set of keys in `m`, and `m.update(w, Some(j))` for a new map with `w` updated.',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: [
        'Inside an action, what does `let j = one_of(self.todo);` do when `self.todo` is `{0, 1, 2}`?',
      ],
      a: [
        'It **forks** into three branches: one with `j = 0`, one with `j = 1`, and one with `j = 2`!',
        'And when `self.todo` is `{}`, `one_of({})` cleanly produces **zero** branches (just like a false `require`).',
      ],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: [
        'Now compare `one_of` with `choose`:',
        'What is `choose x in {3, 1, 2} { x > 1 }`?',
      ],
      a: [
        '`2`!',
        '`choose` does **not** fork and is **not** random. It is a pure, deterministic expression that always returns the **least** element (in canonical order) matching the predicate.',
        'In a 2-worker, 3-job pool (`pool.spock`), picking jobs with `one_of` explores `44` distinct states, while picking with `choose` always takes the smallest job first and explores only `22` — half as many!',
      ],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['And what is `choose x in {} { true }`?'],
      a: [
        'There is **no answer**!',
        'No element of `{}` satisfies `true`, so `choose` has nothing to return. In Typed TLA, that is a **well-definedness (`wd`) error** — never a silent guess.',
      ],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['What is `10 / 0`?'],
      a: [
        'Also **no answer** — a `wd` error (`division by zero`).',
        'In naive untyped logic, `x / 0` is often totalized to an arbitrary unknown number, which lets absurd formulas like `x / 0 == x / 0` "prove"! Typed TLA forbids that completely.',
      ],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['What is `owner[2]` when `owner` is `{ 1 -> true }`?'],
      a: [
        'Also **no answer** — a `wd` error (`the key isn\'t in the map`), because `2` is not in `owner.keys()`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: [
        'Then how do we safely check `10 / self.n < 20` when `n` might be `0`, or `self.owner[2]` when `2` might be missing?',
      ],
      qCode: {
        look: 'editor',
        text: `fn safe_average(self) -> Bool {
    self.n == 0 || 10 / self.n < 20
}

fn safe_owner(self) -> Bool {
    2 in self.owner.keys() ==> self.owner[2]
}`,
      },
      a: [
        'Put the guard on the **left** of `||`, `&&`, or `==>`!',
        'Boolean operators short-circuit strictly left to right. When `self.n == 0` is `true`, `10 / self.n` is never evaluated. When `2 in self.owner.keys()` is `false`, `self.owner[2]` is never touched.',
      ],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['What if you flip the sides and write `10 / self.n < 20 || self.n == 0`?'],
      a: ['Still a `wd` error!', 'Left-to-right evaluation tries `10 / 0` before it ever checks `self.n == 0`.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['One tiny syntax pebble to remember: what is `{ 1 + 1 }`?'],
      a: [
        'The one-element set `{2}` — **not** the integer `2`!',
        'Braces around a single expression always make a singleton set. Use parentheses `(1 + 1)` to group expressions.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Well-Definedness',
      body: [
        'Never ask a question that has no answer.',
        'Guard every division, map lookup, sequence head, and `choose` on the left of a short-circuiting operator — because an undefined expression is a bug, never a convenient truth.',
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
