import type { Chapter } from '../types.ts';

const LOCK_FAIR = `// Processes share one pancake griddle (lock): wait, enter, cook, leave.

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

    action step(self, p: Proc) -> State {
        any { self.want(p), self.enter(p), self.leave(p) }
    }

    action next(self) -> State {
        any p: Proc { self.step(p) }
    }

    fn mutual_exclusion(self) -> Bool {
        all p: Proc, q: Proc {
            self.pc[p] == Critical && self.pc[q] == Critical ==> p == q
        }
    }

    fn served() -> Temporal {
        all p: Proc {
            leads_to(|s: State| s.pc[p] == Waiting, |s: State| s.pc[p] == Critical)
        }
    }
}

model two {
    type Proc = {p1, p2};
    init = State::init;
    next = State::next;
    invariants = [State::mutual_exclusion];
}

model unfair {
    ..two;
    properties = [State::served];
}

model weak {
    ..unfair;
    fairness = [all p: Proc { weakly_fair(|s: State| s.step(p)) }];
}

model strong {
    ..unfair;
    fairness = [all p: Proc { strongly_fair(|s: State| s.step(p)) }];
}`;

export const ch5: Chapter = {
  number: 5,
  slug: '5-waiting-for-pancakes',
  title: 'Waiting for Pancakes',
  subtitle: 'temporal properties, stuttering, weak fairness (WF), and strong fairness (SF)',
  summary:
    'Move from safety ("nothing bad ever happens") to liveness ("something good eventually happens"): why stuttering breaks naive liveness, how weak fairness stops laziness, and why only strong fairness stops starvation.',
  epigraph: {
    quote: 'A lock that lets nobody in is perfectly safe — and completely useless.',
    by: 'The Hungry Diner',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Suppose you write a lock where `enter` is `require false;` — nobody can *ever* get into `Critical`.',
        'Does that lock still satisfy `mutual_exclusion`?',
      ],
      choices: [
        {
          label: 'Yes! `mutual_exclusion` is a **safety** property ("two processes are never in `Critical` at once") — doing nothing never breaks it.',
          correct: true,
        },
        {
          label: 'No! `mutual_exclusion` requires at least one process to enter `Critical`.',
          hint: 'Re-read `self.pc[p] == Critical && self.pc[q] == Critical ==> p == q`. When *nobody* is in `Critical`, the left side is `false`, so the implication is trivially `true`!',
        },
        {
          label: 'Only if `locked` starts as `true`.',
          hint: 'Whether `locked` is `true` or `false`, if no one enters `Critical`, two processes are never in `Critical` together.',
        },
      ],
      a: [
        '**Yes — doing nothing is always safe!**',
        'That is the difference between **safety** (*"something bad never happens"*) and **liveness** (*"something good eventually happens"*). Safety stops two diners from grabbing the same pancake griddle; liveness promises that a hungry diner who gets in line *eventually* gets to cook.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'In Spock, how do we write *"whenever process `p` is `Waiting`, it eventually reaches `Critical`"*?',
      ],
      qCode: {
        look: 'editor',
        title: 'served.spock',
        text: `fn served() -> Temporal {
    all p: Proc {
        leads_to(|s: State| s.pc[p] == Waiting, |s: State| s.pc[p] == Critical)
    }
}`,
      },
      choices: [
        {
          label: 'With a `-> Temporal` function using `leads_to(a, b)`, checked in the model’s `properties = [...]` list.',
          correct: true,
        },
        {
          label: 'By putting `State::served` inside `invariants = [...]`.',
          hint: 'Invariants inspect one single state (`fn(self) -> Bool`). Temporal properties inspect whole *infinite behaviors* (`always`, `eventually`, `leads_to`), so they go in `properties = [...]`!',
        },
        {
          label: 'By adding a `timeout: 0..=10` counter to `State`.',
          hint: 'You don’t need an artificial clock! `leads_to(P, Q)` (TLA+’s `P ~> Q`) means "every time `P` becomes true, `Q` must eventually become true later."',
        },
      ],
      a: [
        '**A `-> Temporal` function in `properties = [...]`, built from `always`, `eventually`, and `leads_to`.**',
        '`leads_to(P, Q)` is shorthand for `always(P ==> eventually(Q))`: no matter when `p` starts waiting, `p` must eventually enter `Critical`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Now let’s add `properties = [State::served]` to our atomic lock from Chapter 2 (`model unfair` in `lock_fair.spock` below) — *without* any `fairness` line yet.',
        'What happens when we run `spock check lock_fair.spock --model unfair`?',
      ],
      qCode: {
        look: 'editor',
        title: 'lock_fair.spock',
        text: LOCK_FAIR,
      },
      choices: [
        {
          label: 'It fails! `p1` enters `Waiting`, and then the entire universe simply stops taking steps ("stutters forever").',
          correct: true,
        },
        {
          label: 'It passes, because `enter(p1)` is enabled so `p1` will take it right away.',
          hint: 'In TLA+ and Spock, `next` only says what steps are *allowed*, never that any step is *forced*! A system is always allowed to pause forever (stutter) unless you add fairness.',
        },
        {
          label: 'It fails with `error: deadlock`.',
          hint: 'There is no deadlock here — `enter(p1)` *is* enabled! The violation is temporal (exit 13): nothing forced anyone to take that enabled step.',
        },
      ],
      a: [
        '**It fails in 2 states, and Spock prints `then stutters forever`!**',
        'In TLA+’s logic of actions, every specification allows **stuttering steps** — moments where the system sits still while the rest of the universe ticks on. (Stuttering is what makes refinement and composition work!) Because nothing told the scheduler *"you must eventually run enabled actions"*, `p1` can wait at the griddle forever while nobody lifts a finger.',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check lock_fair.spock --model unfair',
        text: `$ spock check lock_fair.spock --model unfair --no-cache
error: temporal property State::served is violated
  --> lock_fair.spock:62:19
   |
62 |     properties = [State::served];
   |                   ^^^^^^^^^^^^^
a behavior that violates it, 2 states, then stutters forever:
  1  State::init
       pc = {p1 -> Idle, p2 -> Idle}
       locked = false
  2  State::want(p1)
       pc[p1] = Waiting
unfair: 8 distinct states, depth 4 (15 generated in 0.00 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Aha! Nobody should just go to sleep forever when they can act. So in `model weak`, we add **weak fairness** (`WF`) for every process:',
        '`fairness = [all p: Proc { weakly_fair(|s: State| s.step(p)) }];`',
        'Weak fairness promises: *if an action stays **continuously** enabled without ever turning off, it must eventually happen.*',
        'Does `model weak` pass `State::served`?',
      ],
      choices: [
        {
          label: 'No! `p2` can hog the lock in a loop (`want → enter → leave → want → ...`), repeatedly *disabling* `p1`’s `enter` so `p1` is never continuously enabled!',
          correct: true,
        },
        {
          label: 'Yes! Once `p1` is waiting, weak fairness forces `p1` to get its turn.',
          hint: 'Watch carefully what happens when `p2` grabs the lock! While `p2` is in `Critical`, `locked == true` — so `p1`’s `step(p1)` (`enter(p1)`) becomes **disabled**! That resets weak fairness’s patience clock!',
        },
        {
          label: 'Yes, because there are only 2 processes.',
          hint: 'Even with just 2 processes, `p2` can starve `p1` forever! Look at what Spock finds.',
        },
      ],
      a: [
        '**No — weak fairness still fails, and Spock draws the exact 4-state starvation cycle!**',
        'Look at that lasso trace: `p1` is waiting at state 2. Then `p2` wants, enters (`locked = true`, which **disables** `p1`!), and leaves (`back to 2`), over and over forever.',
        'Because `p1`’s action keeps getting turned *off* every time `p2` enters `Critical`, `p1` is never **continuously** enabled — so weak fairness shrugs and lets `p2` eat every single pancake!',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check lock_fair.spock --model weak',
        text: `$ spock check lock_fair.spock --model weak --no-cache
error: temporal property State::served is violated
  --> lock_fair.spock:62:19
   |
62 |     properties = [State::served];
   |                   ^^^^^^^^^^^^^
a behavior that violates it, 4 states, then back to state 2 forever:
  1  State::init
       pc = {p1 -> Idle, p2 -> Idle}
       locked = false
  2  State::want(p1)
       pc[p1] = Waiting
  3  State::want(p2)
       pc[p2] = Waiting
  4  State::enter(p2)
       pc[p2] = Critical
       locked = true
  back to 2: State::leave(p2)
weak: 8 distinct states, depth 4 (15 generated in 0.01 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'In that cycle (`2 → 3 → 4 → 2 → 3 → 4 → ...`), `p1` is not *continuously* enabled, but every single time `p2` leaves the griddle, `p1` **becomes enabled again** — infinitely often!',
        'What fairness rule forbids ignoring an action that becomes enabled infinitely often?',
      ],
      choices: [
        {
          label: '**Strong fairness** (`strongly_fair(|s: State| s.step(p))`, TLA+’s `SF`).',
          correct: true,
        },
        {
          label: 'Adding `deadlock = false;`.',
          hint: '`deadlock = false` only relaxes dead-end states; it never rules out an infinite starvation cycle.',
        },
        {
          label: 'Putting `weakly_fair` twice in the `fairness` list.',
          hint: 'Writing `WF` twice is still `WF` — `p1` is still interrupted every time `p2` enters!',
        },
      ],
      a: [
        '**Strong fairness (`strongly_fair`)!**',
        'Strong fairness says: *if an action is enabled **infinitely often** (even if it gets disabled in between), it must eventually happen.* Under `model strong`, Spock’s Tarjan SCC liveness checker checks every cycle in the state graph and confirms no starvation cycle survives:',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check lock_fair.spock --model strong',
        text: `$ spock check lock_fair.spock --model strong --no-cache
strong: ok, 8 distinct states, depth 4 (15 generated in 0.01 s) 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Wait — before you slap `strongly_fair` on every model and call it a day, stop and ask a real-world engineering question:',
        'What did that failed `model weak` actually teach us about our *lock design*?',
      ],
      choices: [
        {
          label: 'Our simple spin-lock has no queue or ticket, so without a fair scheduler, a process really *can* starve! To guarantee progress under mere weak fairness, we’d need a fair algorithm (like a FIFO queue or Lamport’s Bakery).',
          correct: true,
        },
        {
          label: 'Nothing — strong fairness is always free in production.',
          hint: 'Real OS schedulers and networks are rarely strongly fair! Often, failing under `weakly_fair` is a clue that your *protocol* needs a queue or turn variable.',
        },
        {
          label: 'That temporal properties are broken in Spock.',
          hint: 'Spock caught a genuine starvation bug in the spin-lock! That lasso trace is pure gold.',
        },
      ],
      a: [
        '**Fairness is an *assumption* about the environment — not a magic wand!**',
        'Weak fairness assumes a thread that is always ready to run will eventually get CPU time (very realistic). Strong fairness assumes a contested lock will eventually hand itself to every waiter (only true if the lock or scheduler itself is fair). When `weakly_fair` finds a starvation loop, decide whether your environment really guarantees `SF` — or whether your design needs a ticket queue!',
      ],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'One practical rule when combining features: suppose `model strong` also adds `symmetry = [Proc];` to shrink the state space.',
        'What will `spock check` do?',
      ],
      choices: [
        {
          label: 'Spock explicitly refuses to check liveness under `symmetry` (exit 150) — put temporal properties in a model without `symmetry`.',
          correct: true,
        },
        {
          label: 'Spock checks liveness `N!` times faster with zero caveats.',
          hint: 'Symmetry collapses permuted states into one representative, which can create fake cycles or merge distinct processes’ waiting loops! So Spock refuses the combination rather than giving a misleading answer.',
        },
        {
          label: 'Spock silently ignores `properties`.',
          hint: 'Spock never silently skips a property you asked it to check!',
        },
      ],
      a: [
        '**Spock refuses liveness under symmetry cleanly (exit 150).**',
        'Keep `symmetry = [Proc]` on your large safety models (where it shrinks the graph up to `N!` safely), and put `properties = [...]` on a separate non-symmetric model using `..base;` inheritance.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Stuttering and Fairness',
      body: [
        'Safety never needs fairness, because standing still cannot break an invariant.',
        'Liveness always needs fairness: weak fairness (`WF`) defeats laziness, while strong fairness (`SF`) defeats conspiracy — and if your protocol needs `SF`, ask whether reality actually promises it.',
      ],
    },
  ],
  files: [{ filename: 'lock_fair.spock', content: LOCK_FAIR }],
  checks: [
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'two',
      expectExit: 0,
      expectContains: ['two: ok, 8 distinct states, depth 4 (15 generated'],
    },
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'unfair',
      expectExit: 13,
      expectContains: [
        'temporal property State::served is violated',
        'then stutters forever:',
      ],
    },
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'weak',
      expectExit: 13,
      expectContains: [
        'temporal property State::served is violated',
        'back to 2: State::leave(p2)',
      ],
    },
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'strong',
      expectExit: 0,
      expectContains: ['strong: ok, 8 distinct states, depth 4 (15 generated'],
    },
  ],
};
