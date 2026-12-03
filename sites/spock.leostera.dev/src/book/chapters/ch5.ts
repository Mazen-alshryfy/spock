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
  subtitle: 'safety vs liveness, closures, Temporal, stuttering, weak fairness, and strong fairness',
  summary:
    'Move from safety to liveness: state closures, always, eventually, leads_to, stuttering steps, weak fairness (WF), the pancake starvation loop, and strong fairness (SF).',
  blocks: [
    // --- Part 1: Safety vs Liveness ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['Suppose two diners `p1` and `p2` share one pancake griddle, with a broken lock where `enter` is `require false;` — nobody can ever enter `Critical`. Does that lock still obey `mutual_exclusion`?'],
      a: [
        'Yes,',
        'two diners are never at the griddle at once if nobody ever enters `Critical`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Does a hungry diner ever get to cook pancakes on that broken lock?'],
      a: ['No,', 'everyone stays hungry forever.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['What do we call a property like `mutual_exclusion` (*"something bad never happens"*)?'],
      a: ['A **safety** property. Doing nothing can never break safety.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['And what do we call a property like *"every waiting diner eventually cooks"* (*"something good eventually happens"*)?'],
      a: ['A **liveness** property.'],
    },
    {
      kind: 'law',
      title: 'The Law of Safety and Liveness',
      body: [
        'Safety says something bad never happens; liveness says something good eventually happens.',
      ],
    },

    // --- Part 2: Closures & Temporal Formulas ---
    {
      kind: 'qa',
      id: 'f5',
      q: ['How do we write a small inline predicate on a state `s` — such as *"diner `p` is `Waiting`"*?'],
      a: [
        'With a closure `|s: State| ...`:',
        '`|s: State| s.pc[p] == Waiting`',
        'Notice there are no braces around the body — remember from Chapter 4 that `{ expr }` builds a singleton set.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Look at the infinite behavior `0 → 1 → 2 → 2 → 2 → ...` (staying at `2` forever). Does `always(|s| s >= 0)` hold?'],
      a: ['Yes,', 'because every single state in the behavior satisfies `s >= 0`.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['On that same behavior `0 → 1 → 2 → 2 → 2 → ...`, does `eventually(|s| s == 2)` hold?'],
      a: ['Yes,', 'because the behavior reaches `2` on step 3.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['On `0 → 1 → 0 → 1 → 0 → 1 → ...`, does `eventually(|s| s == 2)` hold?'],
      a: ['No,', '`2` never appears anywhere along the infinite behavior.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['Can a finite prefix like `0 → 1` alone prove that `eventually(|s| s == 2)` failed?'],
      a: [
        'No,',
        'because `2` might still appear on step 3, or step 1,000! Only an **infinite** behavior where `2` never happens can violate `eventually`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['How do we write *"whenever diner `p` is `Waiting`, `p` must eventually reach `Critical`"* as a `Temporal` property?'],
      a: [
        'With `leads_to(P, Q)` — shorthand for `always(P ==> eventually(Q))`:',
      ],
      aCode: {
        look: 'editor',
        text: `fn served() -> Temporal {
    all p: Proc {
        leads_to(
            |s: State| s.pc[p] == Waiting,
            |s: State| s.pc[p] == Critical,
        )
    }
}`,
      },
    },
    {
      kind: 'rule',
      title: 'The Rule of Temporal Properties',
      body: [
        'Invariants judge single states; `Temporal` formulas (`always`, `eventually`, `leads_to`) judge whole infinite behaviors.',
      ],
    },

    // --- Part 3: Stuttering ---
    {
      kind: 'qa',
      id: 'f11',
      q: ['Now take our atomic lock (`want`, `enter`, `leave`). Suppose `init` runs, and then `want(p1)` runs, leaving `p1: Waiting, p2: Idle, locked: false`. Can a valid behavior simply stand still in that state forever?'],
      a: [
        'Yes,',
        'a step that leaves the state unchanged is called a **stuttering step**, and every specification allows stuttering.',
      ],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Why would a specification allow stuttering at all?'],
      a: [
        'Because in a larger system, the rest of the world may take steps while this component sits idle — and stuttering is what allows a detailed implementation with extra internal steps to match an abstract specification.',
      ],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['In the infinite behavior `init → want(p1) → stutter → stutter → ...`, is `p1` ever `Critical`?'],
      a: [
        'No,',
        'so without any fairness assumption, `served()` is violated in just `2` states, *then stutters forever*.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Stuttering',
      body: [
        'Every specification allows stuttering steps; without fairness, any behavior may stop moving at any state and stay there forever.',
      ],
    },

    // --- Part 4: Weak Fairness (WF) & the Starvation Loop ---
    {
      kind: 'qa',
      id: 'f14',
      q: ['How do we forbid the system from staying frozen forever when an action stays ready to run?'],
      a: [
        'With **weak fairness** (`WF`): `weakly_fair(|s: State| s.step(p))`.',
        'Weak fairness promises: if `step(p)` stays **continuously** enabled without ever turning off, then `step(p)` must eventually happen.',
      ],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Under weak fairness for every process, is `init → want(p1) → stutter → stutter → ...` still allowed?'],
      a: ['No,', 'because `enter(p1)` would stay continuously enabled forever without ever running, which `WF` forbids.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['So under weak fairness for every process, does `served()` hold now?'],
      a: ['Wait — let us trace what `p2` can do while `p1` is `Waiting`.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Start at state 2: `p1: Waiting, p2: Idle, locked: false`. Suppose `want(p2)` runs (state 3), and then `enter(p2)` runs (state 4). What is state 4?'],
      a: ['`p1: Waiting, p2: Critical, locked: true`.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Look closely at state 4 (`locked: true`). Is `enter(p1)` enabled at state 4?'],
      a: [
        'No,',
        'because `enter(p1)` requires `!self.locked`, and `locked` is `true`! `p1`’s `step(p1)` just turned **off**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['Now from state 4, suppose `leave(p2)` runs. Where does `leave(p2)` land?'],
      a: ['Right back at state 2: `p1: Waiting, p2: Idle, locked: false`!'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['If the system repeats `2 → 3 → 4 → 2 → 3 → 4 → ...` forever, was `step(p1)` ever **continuously** enabled from some point on?'],
      a: [
        'No,',
        'every time `p2` entered `Critical` at state 4, `step(p1)` became disabled — resetting weak fairness’s clock! So weak fairness allows `p2` to starve `p1` forever.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Weak Fairness',
      body: [
        'Weak fairness (`WF`) defeats laziness: an action that stays **continuously** enabled must eventually step — but an action that keeps getting disabled can still starve.',
      ],
    },

    // --- Part 5: Strong Fairness (SF) & Reality ---
    {
      kind: 'qa',
      id: 'f21',
      q: ['In that starvation cycle `2 → 3 → 4 → 2 → ...`, how many times does `step(p1)` become enabled?'],
      a: ['**Infinitely often** — once every time `p2` leaves the griddle and returns to state 2.'],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['What fairness rule forbids ignoring an action that becomes enabled infinitely often?'],
      a: [
        '**Strong fairness** (`SF`): `strongly_fair(|s: State| s.step(p))`.',
        'Under `SF`, `p2` cannot hog the griddle forever, and `served()` holds.',
      ],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['If an agent makes your liveness property pass by switching `weakly_fair` to `strongly_fair`, does that mean your lock algorithm is now starvation-free?'],
      a: [
        'Not automatically!',
        'Fairness is an **assumption about the environment**, not a change to your algorithm. Weak fairness says *"a ready thread eventually gets CPU time"* (realistic); strong fairness says *"a contested lock magically gives every waiter a turn"* (often false for a plain spin-lock).',
      ],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['Then what should a human ask when weak fairness reveals a starvation cycle?'],
      a: [
        'Ask whether reality truly guarantees strong fairness — or whether the protocol itself needs a ticket or FIFO queue so liveness holds under weak fairness alone.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Strong Fairness',
      body: [
        'Strong fairness (`SF`) defeats conspiracy: an action enabled **infinitely often** must eventually step — but treat every `SF` line as a serious assumption you are asking reality to keep.',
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
