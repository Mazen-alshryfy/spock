import type { Chapter } from '../types.ts';

const TCOMMIT_SPEC = `// Two-Phase Transaction Commit: every resource manager commits or every one aborts.

type RM;

type RMState = | Working | Prepared | Committed | Aborted

struct State {
    rm_state: Map<RM, RMState>,
}

impl State {
    action init() -> State {
        State { rm_state: { rm -> Working for rm: RM } }
    }

    fn can_commit(self) -> Bool {
        all rm: RM { self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed }
    }

    fn not_committed(self) -> Bool {
        all rm: RM { self.rm_state[rm] != Committed }
    }

    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Prepared) }
    }

    action decide(self, rm: RM) -> State {
        any {
            {
                require self.rm_state[rm] == Prepared && self.can_commit();
                Self { ..self, rm_state: self.rm_state.update(rm, Committed) }
            },
            {
                require self.rm_state[rm] in {Working, Prepared} && self.not_committed();
                Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
            },
        }
    }

    action next(self) -> State {
        any rm: RM { any { self.prepare(rm), self.decide(rm) } }
    }

    fn consistent(self) -> Bool {
        all rm1: RM, rm2: RM {
            !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
        }
    }
}

model three_rms {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}

model unbounded {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}`;

const TCOMMIT_BUG = `// What happens if we forget \`&& self.not_committed()\` on the abort branch?

type RM;

type RMState = | Working | Prepared | Committed | Aborted

struct State {
    rm_state: Map<RM, RMState>,
}

impl State {
    action init() -> State {
        State { rm_state: { rm -> Working for rm: RM } }
    }

    fn can_commit(self) -> Bool {
        all rm: RM { self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed }
    }

    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Prepared) }
    }

    action decide(self, rm: RM) -> State {
        any {
            {
                require self.rm_state[rm] == Prepared && self.can_commit();
                Self { ..self, rm_state: self.rm_state.update(rm, Committed) }
            },
            {
                // Bug: forgot \`&& self.not_committed()\`!
                require self.rm_state[rm] in {Working, Prepared};
                Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
            },
        }
    }

    action next(self) -> State {
        any rm: RM { any { self.prepare(rm), self.decide(rm) } }
    }

    fn no_working_after_commit(self) -> Bool {
        all rm1: RM, rm2: RM {
            self.rm_state[rm1] == Committed ==> self.rm_state[rm2] != Working
        }
    }

    fn consistent(self) -> Bool {
        all rm1: RM, rm2: RM {
            !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
        }
    }
}

model three_rms {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}

model unbounded {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}

model strengthened {
    ..unbounded;
    inductive = [State::consistent, State::no_working_after_commit];
}`;

export const ch7: Chapter = {
  number: 7,
  slug: '7-all-together-or-not-at-all',
  title: 'All Together, or Not at All',
  subtitle: 'meeting Spock: models, Two-Phase Commit, EPR proofs, and breaking guards on purpose',
  summary:
    'Put Typed TLA to work in Spock on Two-Phase Commit: check three_rms, prove unbounded in 0.00 s via EPR, delete a guard on purpose, and follow CTI triage straight to the real bug.',
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Now we meet **Spock** — the tool that runs our Typed TLA specifications.',
        'Suppose resource managers (`type RM;`) are deciding a distributed transaction. Each moves through `Working`, `Prepared`, `Committed`, or `Aborted`.',
        'What is the agreement invariant `consistent`?',
      ],
      a: [
        'No two resource managers may ever split the decision — never one `Aborted` while another is `Committed`:',
      ],
      aCode: {
        look: 'editor',
        text: `fn consistent(self) -> Bool {
    all rm1: RM, rm2: RM {
        !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'Read `tcommit.spock` below. Why does `can_commit` allow each `rm` to be `Prepared || Committed`, instead of only `Prepared`?',
      ],
      qCode: {
        look: 'editor',
        text: TCOMMIT_SPEC,
      },
      a: [
        'Because once `r1` commits, `r1`’s state becomes `Committed` — and `r2` and `r3` still need `can_commit()` to stay true so *they* can commit too!',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Look at the two `model` blocks at the bottom of `tcommit.spock`:',
        '- `three_rms` binds `type RM = {r1, r2, r3};`',
        '- `unbounded` leaves `type RM;` unbound!',
        'What happens when we run `spock check --model three_rms` and `spock prove --model unbounded`?',
      ],
      a: [
        '`three_rms` checks all `34` distinct exact states (`94` generated) in `0.01 s`.',
        'And `unbounded` proves all `5/5` inductive and well-definedness obligations for **every `N >= 1`** resource managers in `0.00 s` inside Spock’s built-in pure-Rust EPR solver!',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock check tcommit.spock --model three_rms --no-cache
three_rms: ok, 34 distinct states, depth 7 (94 generated in 0.01 s) 🖖

$ spock prove tcommit.spock --model unbounded --no-cache
unbounded: proved 5/5 obligations in 0.00 s 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Now break it on purpose! Delete `&& self.not_committed()` from the abort branch (`tcommit_bug.spock`).',
        'What does `spock check --model three_rms` find?',
      ],
      a: [
        'A shortest 6-state counterexample: all three prepare, `r1` commits, and then `r2` aborts!',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock check tcommit_bug.spock --model three_rms --no-cache
error: invariant State::consistent is violated
a shortest behavior to a state that violates it, 6 states:
  1  State::init
       rm_state = {r1 -> Working, r2 -> Working, r3 -> Working}
  2  State::prepare(r1)  rm_state[r1] = Prepared
  3  State::prepare(r2)  rm_state[r2] = Prepared
  4  State::prepare(r3)  rm_state[r3] = Prepared
  5  State::decide(r1)   rm_state[r1] = Committed
  6  State::decide(r2)   rm_state[r2] = Aborted
three_rms: 32 distinct states, depth 6 (87 generated in 0.00 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'And what happens when we run `spock prove tcommit_bug.spock --model unbounded`?',
        'Look at the CTI it picks: `{r0 -> Committed, r1 -> Working}` — and triage says `pre-state is unreachable within 6 steps (strengthen inductive)`.',
        'Why did triage say unreachable even though the protocol has a real bug?',
      ],
      a: [
        'Because *that specific* pre-state (`r0` Committed while `r1` is still `Working`) really *is* unreachable! Triage answered truthfully about that exact pre-state.',
        'Follow triage’s advice and add `no_working_after_commit` to `inductive` (`model strengthened`). Now the prover is cornered onto `{r0 -> Committed, r1 -> Prepared}`, and triage prints the **exact 3-step witness from `State::init` (`real bug`)**:',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock prove tcommit_bug.spock --model strengthened --no-cache
error: State::decide doesn't preserve State::consistent
counterexample to induction:
  pre-state:
    rm_state = {r0 -> Committed, r1 -> Prepared}
  step: State::decide(r1)
    rm_state[r1] = Aborted
triage: pre-state is reachable in 3 steps (real bug):
  1  State::init
       rm_state = {r0 -> Working, r1 -> Working}
  2  State::prepare(r1)  rm_state[r1] = Prepared
  3  State::prepare(r0)  rm_state[r0] = Prepared
  4  State::decide(r0)   rm_state[r0] = Committed`,
      },
    },
    {
      kind: 'law',
      title: 'The Law of Breaking Things',
      body: [
        'A green spec proves nothing until you have seen it turn red.',
        'Delete a guard on purpose, watch finite checking and unbounded proving both catch the flaw, and let CTI triage separate missing inductive facts from real reachable bugs.',
      ],
    },
  ],
  files: [
    { filename: 'tcommit.spock', content: TCOMMIT_SPEC },
    { filename: 'tcommit_bug.spock', content: TCOMMIT_BUG },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'tcommit.spock',
      model: 'three_rms',
      expectExit: 0,
      expectContains: ['three_rms: ok, 34 distinct states, depth 7 (94 generated'],
    },
    {
      command: 'prove',
      specFile: 'tcommit.spock',
      model: 'unbounded',
      expectExit: 0,
      expectContains: ['unbounded: proved 5/5 obligations'],
    },
    {
      command: 'check',
      specFile: 'tcommit_bug.spock',
      model: 'three_rms',
      expectExit: 12,
      expectContains: [
        'invariant State::consistent is violated',
        '6 states:',
        '32 distinct states, depth 6 (87 generated',
      ],
    },
    {
      command: 'prove',
      specFile: 'tcommit_bug.spock',
      model: 'unbounded',
      expectExit: 12,
      expectContains: [
        "State::decide doesn't preserve State::consistent",
        'triage: pre-state is unreachable within 6 steps',
      ],
    },
    {
      command: 'prove',
      specFile: 'tcommit_bug.spock',
      model: 'strengthened',
      expectExit: 12,
      expectContains: [
        "State::decide doesn't preserve State::consistent",
        'triage: pre-state is reachable in 3 steps (real bug):',
      ],
    },
  ],
};
