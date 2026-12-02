import type { Chapter } from '../types.ts';

const POOL_SPEC = `// Workers take jobs from a pool. Which job? Any one, or the smallest one.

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

const GUARDED_SPEC = `// Guard every partial operation before you run it.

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
  title: 'Pockets, Maps, and Dividing by Zero',
  subtitle: 'sets, maps, quantifiers, choose, and loud well-definedness (wd)',
  summary:
    'Work with Set<T>, Map<K, V>, Option<T>, quantifiers, and deterministic choose — and learn why Spock turns division by zero and missing map keys into loud errors instead of silent lies.',
  epigraph: {
    quote: 'An answer to a nonsensical question is worse than no answer at all.',
    by: 'Well-Definedness',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Suppose we have a jar of numbered jobs `todo: Set<Job>` and a bench of workers, each holding either nothing (`None`) or one job (`Some(j)`).',
        'How do we write "remove job `j` from `todo`" and "add job `j` to `done`" on sets in Spock?',
      ],
      choices: [
        {
          label: '`self.todo - {j}` for removal, and `self.done | {j}` for union.',
          correct: true,
        },
        {
          label: '`self.todo.remove(j)` and `self.done.insert(j)`.',
          hint: 'Spock uses algebraic set operators: `|` for union, `&` for intersection, `-` for difference, `<=` for subset, and `in` for membership. (`.remove(k)` is for maps!)',
        },
        {
          label: '`self.todo - j` and `self.done + j`.',
          hint: 'Watch the types! `self.todo` is a `Set<Job>`, while `j` is a `Job`. Wrap `j` in braces `{j}` to make a singleton set.',
        },
      ],
      a: [
        '**`self.todo - {j}` and `self.done | {j}`.**',
        'Set operations in Spock are crisp and value-oriented: `x in s` (membership), `s | t` (union), `s & t` (intersection), `s - t` (difference), `s <= t` (subset), and `s.len()` (size).',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'Look at how we initialize every worker’s slot in `pool.spock`:',
        '`doing: { w -> None for w: Worker }`',
        'And later, when a worker finishes a job:',
        '`require let Some(j) = self.doing[w];`',
        'What does `require let Some(j) = ...` do if `self.doing[w]` is `None`?',
      ],
      choices: [
        {
          label: 'It acts as a pattern-matching guard: if `self.doing[w]` is `None`, the action is disabled; if it is `Some(j)`, `j` is bound for the rest of the action.',
          correct: true,
        },
        {
          label: 'It crashes the checker because `None` does not match `Some(j)`.',
          hint: 'Just like `require cond;`, a non-matching `require let` simply disables that action in that state!',
        },
        {
          label: 'It sets `j` to `0` as a default.',
          hint: 'Never! Spock never invents default values out of thin air.',
        },
      ],
      a: [
        '**It guards the action and unpacks `j` in one clean line!**',
        'When `self.doing[w]` is `None`, `finish(w)` produces zero successors. When it is `Some(j)`, `j` is in scope right below so we can move it into `done: self.done | {j}`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Now compare the two ways a worker can grab a job in `pool.spock` below:',
        '- `take_any`: `let j = one_of(self.todo);`',
        '- `take_least`: `let j = choose j in self.todo { true };`',
        'Wait — both pick a job from `self.todo`! Why does `any_order` have **44 distinct states** while `in_order` has only **22**?',
      ],
      qCode: {
        look: 'editor',
        title: 'pool.spock',
        text: POOL_SPEC,
      },
      choices: [
        {
          label: '`one_of` branches nondeterministically on *every* job in `self.todo`; `choose` deterministically picks the single *least* element.',
          correct: true,
        },
        {
          label: '`choose` picks one random job at startup and reuses it.',
          hint: '`choose` is never random! In Spock, `choose x in s { p }` is *completely deterministic*: it always returns the **least** element in canonical value order satisfying `p`.',
        },
        {
          label: '`one_of` ignores `require`, so workers take twice as many jobs.',
          hint: 'Both obey `require`! The difference is that `one_of({0, 1, 2})` forks into 3 worlds (taking 0, taking 1, or taking 2), while `choose` always takes `0`.',
        },
      ],
      a: [
        '**`one_of` forks into every element; `choose` deterministically picks the least one!**',
        'In `any_order`, `w1` can grab job `0`, `1`, or `2` first — 3 forks! In `in_order`, `choose` always picks the smallest available job (`0`, then `1`, then `2`), cutting the reachable states exactly in half from `44` to `22`.',
        '*(Tiny warning to tuck in your pocket: because `choose` picks the least value in canonical order, avoid `choose` over a `symmetry` atom sort — renaming atoms changes which one is least!)*',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check pool.spock',
        text: `$ spock check pool.spock --model any_order --no-cache
any_order: ok, 44 distinct states, depth 7 (97 generated in 0.01 s) 🖖

$ spock check pool.spock --model in_order --no-cache
in_order: ok, 22 distinct states, depth 7 (37 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Look closely at `take_least` in `pool.spock`:',
        '`require self.doing[w] == None && self.todo.len() > 0;`',
        '`let j = choose j in self.todo { true };`',
        'Why did `take_least` need `self.todo.len() > 0`, whereas `take_any` did *not*?',
      ],
      choices: [
        {
          label: '`one_of({})` cleanly produces zero branches; `choose` on an empty set has no element to return and raises an evaluation error!',
          correct: true,
        },
        {
          label: 'Because `choose` only works on sets with at least 2 elements.',
          hint: 'A 1-element set `{2}` works great — `choose` returns `2`! The problem is an *empty* set `{}`, where no element satisfies the predicate.',
        },
        {
          label: 'It didn’t need it — it was just defensive style.',
          hint: 'Remove `&& self.todo.len() > 0` and try it: as soon as `todo` empties, `choose` fails loudly with an evaluation error!',
        },
      ],
      a: [
        '**Because `one_of({})` produces zero steps, while an empty `choose` is an evaluation error!**',
        '`one_of` is a branching action construct: zero elements means zero forks (just like a false `require`). `choose` is a *pure expression* that promises to return a `Job` — and when no `Job` matches, there is no valid answer.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'What about other partial questions that have no sensible answer — like `10 / 0`, or looking up a missing key `self.owner[2]` when `owner` only has key `1`?',
        'Look at `oops.spock`. What happens when we check `divide` and `lookup`?',
      ],
      qCode: {
        look: 'editor',
        title: 'oops.spock',
        text: OOPS_SPEC,
      },
      choices: [
        {
          label: 'Both stop immediately with loud evaluation errors (exit 150): `division by zero` and `the key isn\'t in the map`.',
          correct: true,
        },
        {
          label: '`10 / 0` evaluates to `0`, and `self.owner[2]` returns `false`.',
          hint: 'Never! Inventing `0` or `false` when an expression is undefined would make broken specs silently pass!',
        },
        {
          label: 'Spock treats both as `true` so the invariant passes.',
          hint: 'In naive SMT encodings, totalizing `x / 0` as an arbitrary value can actually let `x / 0 == x / 0` "prove"! Spock refuses that trap with explicit well-definedness (`wd`) checks.',
        },
      ],
      a: [
        '**Loud evaluation errors — exit code 150 — pointing straight at the offending expression and state!**',
        'Spock’s semantics are *partial and fail-loud*: division by zero, modulo by zero, out-of-domain map lookup `m[k]`, empty sequence `head()`/`tail()`, and empty `choose` are never swept under the rug. Even in `spock prove`, the prover generates explicit **well-definedness (`wd`) obligations** so an inductive proof can never cheat by dividing by zero!',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check oops.spock',
        text: `$ spock check oops.spock --model divide --no-cache
error: computing the initial states: evaluating State::average_is_small: division by zero
  --> oops.spock:19:9
   |
19 |         10 / self.n < 20
   |         ^^^^^^^^^^^
while exploring the last state of, 1 state:
  1  State::init
       n = 0
       owner = {1 -> true}

$ spock check oops.spock --model lookup --no-cache
error: computing the initial states: evaluating State::two_is_owned: the key isn't in the map
  --> oops.spock:23:9
   |
23 |         self.owner[2]
   |         ^^^^^^^^^^^^^`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'How do we make `average_is_small` and `two_is_owned` well-defined in *every* state, including `State::init` where `n = 0` and key `2` is absent?',
      ],
      qCode: {
        look: 'editor',
        title: 'guarded.spock',
        text: GUARDED_SPEC,
      },
      choices: [
        {
          label: 'Short-circuit guard them on the left of `||`, `&&`, or `==>`: `self.n == 0 || 10 / self.n < 20` and `2 in self.owner.keys() ==> self.owner[2]`.',
          correct: true,
        },
        {
          label: 'Put the guard on the *right*, as in `10 / self.n < 20 || self.n == 0`.',
          hint: 'Watch the order! Boolean operators (`&&`, `||`, `==>`) short-circuit **left to right**. Putting `10 / self.n` first still divides by zero before `self.n == 0` is ever checked!',
        },
        {
          label: 'Wrap the expression in `try { ... } catch { true }`.',
          hint: 'Spock has no exceptions or `try`/`catch` — you state the domain guard explicitly with `||`, `&&`, `==>`, or `if`.',
        },
      ],
      a: [
        '**Guard them on the left with short-circuiting `||`, `&&`, or `==>`!**',
        'Because `&&`, `||`, and `==>` evaluate strictly left to right, when `self.n == 0` is `true`, `10 / self.n` is never evaluated; when `2 in self.owner.keys()` is `false`, `self.owner[2]` is never touched. And `spock check guarded.spock` sails right through:',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check guarded.spock',
        text: `$ spock check guarded.spock --no-cache
guarded: ok, 3 distinct states, depth 3 (3 generated in 0.00 s) 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'One quick syntax pitfall before we leave sets and maps! Suppose you write a closure for a predicate:',
        '`|s: State| { s.todo.len() == 0 }`',
        'Is that a closure returning a `Bool`?',
      ],
      choices: [
        {
          label: 'No! Braces around one value make a *set*, so `{ s.todo.len() == 0 }` is a `Set<Bool>` of size 1! Write `|s: State| s.todo.len() == 0`.',
          correct: true,
        },
        {
          label: 'Yes — braces around an expression are always optional.',
          hint: 'Gotcha! In Spock, `{ expr }` is a *singleton set literal* (like `{j}` in `self.todo - {j}`). Group expressions with parentheses `( ... )`, not braces!',
        },
        {
          label: 'No — closures use `fn(s)` instead of `|s: State|`.',
          hint: 'Closures really do use `|s: State| ...` — the trap is the `{ ... }` turning the body into a 1-element set!',
        },
      ],
      a: [
        '**No — `{ x }` is a singleton set!**',
        'Remember that rule and you will dodge the #1 newcomer typo in Spock: write `|s: State| s.todo.len() == 0` without braces (use parentheses `(...)` for grouping). And in a `match` arm, where braces *do* start a block, wrap a set literal in parentheses: `None => ({})`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Well-Definedness',
      body: [
        'Never ask a question that has no answer.',
        'Guard every division, every map lookup, every sequence head, and every `choose` on the left of a short-circuiting operator — because an undefined expression is a bug, never a convenient truth.',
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
