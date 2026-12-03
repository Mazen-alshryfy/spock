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
  subtitle: 'safety vs liveness, stuttering, weak fairness (WF), and strong fairness (SF)',
  summary:
    'Move from safety ("nothing bad happens") to liveness ("something good eventually happens"): why stuttering breaks naive liveness, how weak fairness stops laziness, and why only strong fairness stops starvation.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Imagine a pancake griddle with a broken lock: nobody can *ever* get into `Critical`.',
        'Does that broken lock still obey `mutual_exclusion`?',
      ],
      a: [
        'Yes,',
        'two hungry diners are never at the griddle at once if *nobody* ever gets to cook.',
        '`mutual_exclusion` is a **safety** property: it says *"something bad never happens."* Doing nothing is always safe.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Then what kind of promise says *"a hungry diner who starts waiting eventually gets to cook"*?'],
      a: [
        'A **liveness** property: *"something good eventually happens."*',
        'In Typed TLA, we write liveness as a `Temporal` formula over whole infinite behaviors:',
      ],
      aCode: {
        look: 'editor',
        text: `fn served() -> Temporal {
    all p: Proc {
        leads_to(|s: State| s.pc[p] == Waiting, |s: State| s.pc[p] == Critical)
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['How do you read `leads_to(P, Q)` aloud?'],
      a: [
        '*"Whenever `P` becomes true, `Q` must eventually become true later."*',
        'It is shorthand for `always(P ==> eventually(Q))`. Unlike an invariant, a single snapshot can never break `leads_to` — only an **infinite** behavior where `p` waits forever can break it.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Take our atomic lock from Chapter 2 (`want`, `enter`, `leave`).',
        'Suppose `p1` runs `want(p1)`, so `p1` is now `Waiting` and `locked` is `false`.',
        'Can a valid behavior simply stop taking steps right there and stay in that state forever?',
      ],
      a: [
        'Yes,',
        'in Typed TLA, a step that leaves the state unchanged is called a **stuttering step**. Every specification allows stuttering forever — because in a larger system, the rest of the world might be busy doing other things while this lock sits idle.',
        'So without any fairness assumption, `served()` is **violated** in just 2 states:',
        '1. `init` → 2. `want(p1)` → *then stutters forever*.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Wait — why would a specification ever *want* stuttering?'],
      a: [
        'Because stuttering is what makes **refinement** work!',
        'If a fast low-level implementation takes three tiny internal steps while an abstract specification takes one big step, the extra internal steps look like stuttering to the abstract spec. Allowing stuttering lets them agree.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Okay! So to rule out a lazy universe that just freezes forever, we add **weak fairness** (`WF`) for each process `p`:',
        '`weakly_fair(|s: State| s.step(p))`',
        'What does weak fairness promise?',
      ],
      a: [
        '*"If `step(p)` stays **continuously** enabled from some point on without ever turning off, then `step(p)` must eventually happen."*',
        'Now the system cannot freeze at state 2: `p1`’s `enter(p1)` would stay continuously enabled forever, which `WF` forbids!',
      ],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'Great — so with `weakly_fair` on every process, is `served()` guaranteed now?',
      ],
      a: [
        'Wait — watch what `p2` can do while `p1` is `Waiting`!',
        '1. `init`',
        '2. `want(p1)` — `p1` is `Waiting`, `locked = false`',
        '3. `want(p2)` — `p2` is `Waiting`',
        '4. `enter(p2)` — `p2` is `Critical`, **`locked = true`**!',
        '5. `leave(p2)` — back to state 2!',
        'And repeat `2 → 3 → 4 → 2 → 3 → 4 → ...` forever!',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: [
        'Hold on! Why didn’t weak fairness stop `p2` from hogging the griddle forever in that loop?',
      ],
      a: [
        'Look at state 4, while `p2` is in `Critical`!',
        'At state 4, `locked` is `true`, so `enter(p1)` is **disabled**! Every time `p2` enters `Critical`, `p1`’s action turns *off* for a moment — resetting weak fairness’s clock!',
        'Because `step(p1)` is never **continuously** enabled, weak fairness allows `p1` to starve forever.',
      ],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: [
        'In that starvation loop, `p1` is not *continuously* enabled — but every time `p2` leaves the griddle, `p1` becomes enabled **again and again**, infinitely often.',
        'What kind of fairness rules out ignoring an action that is enabled infinitely often?',
      ],
      a: [
        '**Strong fairness** (`SF`):',
        '`strongly_fair(|s: State| s.step(p))`',
        'Strong fairness promises: *"If `step(p)` is enabled **infinitely often**, it must eventually happen."* Under `SF`, `p2` can no longer conspire to starve `p1`, and `served()` holds!',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: [
        'Pause like a wise human reviewing an agent’s spec!',
        'If your agent makes liveness pass by changing `weakly_fair` to `strongly_fair`, should you immediately cheer?',
      ],
      a: [
        'Not so fast!',
        'Fairness is an **assumption about reality**, not a feature of your algorithm. Weak fairness says *"a thread that stays ready will eventually get CPU"* (usually true). Strong fairness says *"a contested lock will magically pick every waiter eventually"* (often *false* for a plain spin-lock!).',
        'When `WF` hands you a starvation loop, ask: *"Does the real system actually guarantee `SF` — or should we add a ticket or FIFO queue to the protocol?"*',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Stuttering and Fairness',
      body: [
        'Safety never needs fairness, because standing still cannot break an invariant.',
        'Liveness always needs fairness: weak fairness (`WF`) defeats laziness, while strong fairness (`SF`) defeats conspiracy — and every fairness line is a promise you are asking reality to keep.',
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
