import type { Chapter } from '../types.ts';

const EVENS_SPEC = `// A counter that climbs by two. It never lands on 7, but why?

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        Self { ..self, x: self.x + 2 }
    }

    fn never_seven(self) -> Bool {
        self.x != 7
    }

    fn even(self) -> Bool {
        self.x % 2 == 0
    }

    fn small(self) -> Bool {
        self.x <= 20
    }
}

model ten_steps {
    init = State::init;
    next = State::next;
    invariants = [State::never_seven];
    constraints = [State::small];
    deadlock = false;
}

model forever {
    init = State::init;
    next = State::next;
    invariants = [State::never_seven];
    deadlock = false;
}

model forever_even {
    ..forever;
    inductive = [State::even];
}`;

export const ch6: Chapter = {
  number: 6,
  slug: '6-climbing-past-infinity',
  title: 'Climbing Past Infinity',
  subtitle: 'proving for all N, inductive invariants, CTIs, and automatic triage',
  summary:
    'Step off the finite map: move from spock check to spock prove, discover why true invariants still fail induction, read a Counterexample to Induction (CTI), and use automatic triage to separate real bugs from missing inductive facts.',
  epigraph: {
    quote: 'You cannot count to infinity — but you can prove a rule that holds on every rung of the ladder.',
    by: 'Mathematical Induction',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Picture a ladder that starts at rung `0` and climbs by `2` on every step: `0, 2, 4, 6, 8, ...` forever.',
        'In `evens.spock`, `model ten_steps` uses `constraints = [State::small]` (`self.x <= 20`) so `spock check` can finish in 11 distinct states.',
        'What happens if we drop `constraints` and run `spock check` on an unbounded counter?',
      ],
      choices: [
        {
          label: 'Explicit BFS keeps discovering new states (`22, 24, 26, ...`) forever until it hits `--max-distinct` or runs out of memory.',
          correct: true,
        },
        {
          label: 'BFS notices the pattern after 100 steps and stops early.',
          hint: 'Explicit-state BFS checks concrete states one by one — it never guesses! To prove something for *all* integers or *all* `N` nodes, we switch from `spock check` to `spock prove`.',
        },
        {
          label: 'Spock refuses to compile any `State` field of type `Int`.',
          hint: '`x: Int` compiles completely fine! You just need either a finite bound (`constraints` / range) for `spock check`, or an inductive proof via `spock prove`.',
        },
      ],
      a: [
        '**Explicit BFS can only explore *finite* worlds.**',
        'Checking `x <= 20` (or `type Proc = {p1, p2, p3}`) is phenomenal for catching bugs in milliseconds. But what if we want certainty for **every** step forever — or **every** number of nodes `N`? For that, we ask **`spock prove`**!',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'How does `spock prove` verify an invariant `Ind` for infinitely many states without enumerating them?',
        'Think of knocking down an infinite line of dominoes:',
      ],
      choices: [
        {
          label: 'By **induction**: prove (1) every initial state satisfies `Ind`, (2) every `next` step from any `Ind` state lands in an `Ind` state, (3) `Ind` implies our safety `invariants` — plus well-definedness (`wd`) of every piece.',
          correct: true,
        },
        {
          label: 'By running `spock check` for `N = 1, 2, 3, 4, 5` and assuming `N >= 6` behaves the same.',
          hint: 'Many distributed bugs only appear at `N = 4` or `N = 7`! Checking a few small `N` is testing; induction is a *proof* for every `N`.',
        },
        {
          label: 'By replacing `Int` with `0..=1000` behind the scenes.',
          hint: 'No! `spock prove` reasons over *true unbounded mathematical integers* and *unbounded abstract sorts* using Spock’s built-in EPR solver and Z3/cvc5.',
        },
      ],
      a: [
        '**Three dominoes (plus well-definedness):**',
        '1. **Initiation:** `init ==> Ind` (the first domino falls).',
        '2. **Consecution:** `Ind && next ==> Ind\'` (every falling domino knocks down the next).',
        '3. **Safety:** `Ind ==> invariant` (falling dominoes are always safe).',
        '4. **Well-definedness (`wd`):** no division by zero or missing map key anywhere along the way!',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Let’s try `spock prove` on `evens.spock` right now!',
        'We know `self.x != 7` (`never_seven`) is 100% true on every reachable rung (`0, 2, 4, 6, 8, ...`).',
        'So if we run `spock prove evens.spock --model forever` with *only* `invariants = [State::never_seven]`, will the proof succeed?',
      ],
      qCode: {
        look: 'editor',
        title: 'evens.spock',
        text: EVENS_SPEC,
      },
      choices: [
        {
          label: 'No! Consecution fails: starting from `x = 5` (which satisfies `x != 7`!), one `next` step lands on `x = 7`!',
          correct: true,
        },
        {
          label: 'Yes! Because `0` is even and adding `2` never produces `7`.',
          hint: 'Wait — *you* know `x` is even, because you remember starting at `0`! Does `never_seven` (`self.x != 7`) say anything about `x` being even? Look closely at the consecution rule: it assumes *only* `x != 7`, and tests *any* state satisfying that!',
        },
        {
          label: 'No — initiation fails at `x = 0`.',
          hint: 'At `State::init`, `x = 0`, and `0 != 7` is completely true! Initiation passes; it’s the *step* case (consecution) that breaks.',
        },
      ],
      a: [
        '**No — and that is the single most important secret of inductive proofs!**',
        'In the consecution step (`Ind && next ==> Ind\'`), the prover forgets the history of how we got here. It asks: *"Pick **any** state in the entire universe where `x != 7`. If I take one step (`x + 2`), is the result still `!= 7`?"*',
        'The prover immediately raises its hand: *"What if `x = 5`?! `5 != 7`, and `5 + 2 = 7`!"* That two-state witness (`x = 5 → x = 7`) is called a **Counterexample to Induction (CTI)**.',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock prove evens.spock --model forever',
        text: `$ spock prove evens.spock --model forever --no-cache
error: State::next doesn't preserve State::never_seven
  --> evens.spock:16:8
   |
16 |     fn never_seven(self) -> Bool {
   |        ^^^^^^^^^^^
counterexample to induction:
  pre-state:
    x = 5
  step: State::next
    x = 7
triage: pre-state is unreachable within 6 steps (strengthen \`inductive\`)
forever: failed (2/3 proved, 1 failed in 0.53 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Look at the line right under the CTI:',
        '`triage: pre-state is unreachable within 6 steps (strengthen inductive)`',
        'Why is that automatic **CTI triage** line so helpful when a proof fails?',
      ],
      choices: [
        {
          label: 'A CTI can mean two totally different things: a **real protocol bug** (the pre-state is reachable from `init`), or a **too-weak invariant** (the pre-state is unreachable). Triage checks reachability automatically and tells you which one you have!',
          correct: true,
        },
        {
          label: 'Triage automatically rewrites your `.spock` file to fix the bug.',
          hint: 'Spock never silently edits your spec — it tells *you* whether to fix the protocol or strengthen `inductive = [...]`.',
        },
        {
          label: 'Triage means the solver ran out of time and gave up.',
          hint: 'Not at all! The solver proved that `x = 5 -> x = 7` violates induction, and then triage ran a bounded reachability check from `State::init` to see whether `x = 5` is actually reachable.',
        },
      ],
      a: [
        '**Because a CTI is always one of two things: a real bug, or a missing inductive fact!**',
        'Without triage, staring at a CTI leaves you wondering: *"Wait — can my system actually reach `x = 5`, or is `x = 5` impossible?"* Spock runs automatic CTI triage (`--triage-depth 6` by default): if the pre-state is reachable, it prints the full witness trace from `State::init`; if not, it tells you right away to **strengthen `inductive`**!',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'We know *why* `x = 5` is unreachable: `x` is always **even** (`self.x % 2 == 0`).',
        'Look at `model forever_even` in `evens.spock`:',
        '`inductive = [State::even];`',
        'Check all three dominoes in your head: does `State::even` hold at `init`, survive `x + 2`, and imply `x != 7`?',
      ],
      choices: [
        {
          label: 'Yes! `0` is even, `even + 2` is even, and no even number equals `7` — so `spock prove` discharges all `7/7` obligations!',
          correct: true,
        },
        {
          label: 'No — we also have to put `State::never_seven` inside `inductive = [...]`.',
          hint: 'You *can* list multiple conjuncts in `inductive = [c1, c2, ...]` (and Spock proves them in parallel!), but here `State::even` alone already implies `State::never_seven`!',
        },
        {
          label: 'No — `%` is not supported in `spock prove`.',
          hint: 'Integer arithmetic including `%` works in `spock prove` — and notice Spock also proves the well-definedness of `x % 2` (`2 != 0`) automatically!',
        },
      ],
      a: [
        '**Yes — `7/7 obligations` proved in 0.01 seconds, for *every* integer to infinity!**',
        'You just kept your simple safety goal `invariants = [State::never_seven]` clean, and gave the prover the stronger inductive helper `inductive = [State::even]`. Spock checked initiation, consecution, safety (`even ==> never_seven`), and well-definedness — and cached every single verification condition by its BLAKE3 hash.',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock prove evens.spock --model forever_even',
        text: `$ spock prove evens.spock --model forever_even --no-cache
forever_even: proved 7/7 obligations in 0.01 s 🖖`,
      },
    },
    {
      kind: 'interlude',
      heading: 'Take a deep breath.',
      note: 'You just stepped off the finite map and proved a property across infinitely many states — without a single manual proof tactic.',
      reserve: 'This space reserved for Plomeek soup stains.',
    },
    {
      kind: 'law',
      title: 'The Law of Induction',
      body: [
        'A true invariant can still fail induction if it forgets why unreachable pre-states cannot happen.',
        'Read the CTI and its triage: if the pre-state is reachable, fix the protocol; if it is unreachable, teach `inductive` the fact that rules it out.',
      ],
    },
  ],
  files: [{ filename: 'evens.spock', content: EVENS_SPEC }],
  checks: [
    {
      command: 'check',
      specFile: 'evens.spock',
      model: 'ten_steps',
      expectExit: 0,
      expectContains: ['ten_steps: ok, 11 distinct states, depth 11 (12 generated'],
    },
    {
      command: 'prove',
      specFile: 'evens.spock',
      model: 'forever',
      expectExit: 12,
      expectContains: [
        "State::next doesn't preserve State::never_seven",
        'x = 5',
        'x = 7',
        'triage: pre-state is unreachable within 6 steps',
      ],
    },
    {
      command: 'prove',
      specFile: 'evens.spock',
      model: 'forever_even',
      expectExit: 0,
      expectContains: ['forever_even: proved 7/7 obligations'],
    },
  ],
};
