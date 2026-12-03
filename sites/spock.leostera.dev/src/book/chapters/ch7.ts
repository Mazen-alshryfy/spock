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
  subtitle: 'meeting Spock: models, Two-Phase Commit, EPR proofs, and CTI triage',
  summary:
    'Meet Spock on a real distributed protocol: build tcommit.spock, run spock check on three_rms, prove unbounded for all N in 0.00 s via EPR, then break a guard on purpose and watch CTI triage hunt down the bug.',
  blocks: [
    // --- Part 1: Designing Two-Phase Commit ---
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Now we meet **Spock** — the checker and prover that executes everything we learned in Chapters 1 through 6.',
        'Suppose a set of database shards (`type RM;`) is running one shared transaction, and each shard moves through `| Working | Prepared | Committed | Aborted`.',
        'By the Third Rule of Type Sizes, how big is `Map<RM, RMState>` for `3` shards?',
      ],
      a: ['`4³ = 64` possible snapshots — tiny and fast to check!'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['What is the agreement invariant `consistent` of Two-Phase Commit?'],
      a: ['Never one shard `Aborted` while another is `Committed`:'],
      aCode: {
        look: 'editor',
        text: `fn consistent(self) -> Bool {
    all rm1: RM, rm2: RM {
        !(self.rm_state[rm1] == Aborted
          && self.rm_state[rm2] == Committed)
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Is `{r1 -> Prepared, r2 -> Committed, r3 -> Prepared}` consistent?'],
      a: ['Yes,', 'nobody is `Aborted`. One shard is allowed to commit before the others finish committing.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Is `{r1 -> Aborted, r2 -> Committed, r3 -> Prepared}` consistent?'],
      a: ['No,', '`r1` aborted while `r2` committed — a split decision.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Look at `can_commit` in `tcommit.spock`: why does it allow every `rm` to be `Prepared || Committed`, instead of only `Prepared`?'],
      qCode: {
        look: 'editor',
        text: `fn can_commit(self) -> Bool {
    all rm: RM {
        self.rm_state[rm] == Prepared
        || self.rm_state[rm] == Committed
    }
}`,
      },
      a: [
        'Because as soon as `r1` commits, `rm_state[r1]` becomes `Committed`. If `can_commit` required `Prepared` only, `r2` and `r3` could never commit after `r1`!',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['And what guard stops a shard from aborting after another shard has already committed?'],
      a: ['`self.not_committed()`, which checks `all rm: RM { self.rm_state[rm] != Committed }`.'],
    },

    // --- Part 2: Models & spock check ---
    {
      kind: 'qa',
      id: 'f7',
      q: ['How do we tell Spock which concrete atoms to use, where to start, how to step, and what invariants to check?'],
      a: ['With a `model` block:'],
      aCode: {
        look: 'editor',
        text: `model three_rms {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Why did `three_rms` set `deadlock = false;`?'],
      a: [
        'Because once every shard has decided (`Committed` or `Aborted`), no further action is enabled — stopping when the transaction is over is expected.',
      ],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['What happens when we run `spock check tcommit.spock --model three_rms`?'],
      a: [
        'Spock compiles the spec to native machine code and explores all `34` distinct reachable states (`94` transitions generated, depth `7`) in `0.01 s`, storing exact states with zero fingerprint collisions:',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock check tcommit.spock --model three_rms --no-cache
three_rms: ok, 34 distinct states, depth 7 (94 generated in 0.01 s) 🖖`,
      },
    },
    {
      kind: 'rule',
      title: 'The Rule of Finite Checking',
      body: [
        'Bind abstract atom sorts to `2` or `3` names first and run `spock check` — small finite models catch most design flaws in milliseconds.',
      ],
    },

    // --- Part 3: Unbounded Models & spock prove ---
    {
      kind: 'qa',
      id: 'f10',
      q: ['Now `three_rms` proved `consistent` for `N = 3` shards. How do we write a model that asks Spock to prove `consistent` for **every** `N >= 1`?'],
      a: [
        'Simply leave `type RM;` unbound in the model!',
      ],
      aCode: {
        look: 'editor',
        text: `model unbounded {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['What happens when we run `spock prove tcommit.spock --model unbounded`?'],
      a: [
        'Spock splits initiation, consecution, safety, and well-definedness into `5` obligations and discharges all `5/5` in `0.00 s` inside its built-in pure-Rust EPR solver — without even spawning an external solver:',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock prove tcommit.spock --model unbounded --no-cache
unbounded: proved 5/5 obligations in 0.00 s 🖖`,
      },
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Why did `consistent` succeed directly without needing an extra `inductive` list here?'],
      a: [
        'Check consecution in your head: nobody can commit while anyone is `Aborted` (blocked by `can_commit`), and nobody can abort while anyone is `Committed` (blocked by `not_committed`). So `consistent` is *already* inductive on its own.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Unbounded Proofs',
      body: [
        'Leave abstract atom sorts and constants unbound in a model and run `spock prove` to verify safety for every size `N` at once.',
      ],
    },

    // --- Part 4: Breaking It on Purpose & CTI Triage ---
    {
      kind: 'qa',
      id: 'f13',
      q: ['Suppose we test our invariant by breaking the protocol on purpose: we delete `&& self.not_committed()` from the abort branch (`tcommit_bug.spock`). What does `spock check --model three_rms` report?'],
      a: ['A shortest `6`-state counterexample showing all three shards preparing, `r1` committing, and `r2` aborting:'],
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
      kind: 'law',
      title: 'The Law of Breaking Things',
      body: [
        'Never trust a green check until you have broken a guard on purpose and watched it turn red.',
      ],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['Now what happens when we run `spock prove tcommit_bug.spock --model unbounded`?'],
      a: [
        'Consecution fails and hands back a CTI — **and** notice what triage says right beneath it:',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock prove tcommit_bug.spock --model unbounded --no-cache
error: State::decide doesn't preserve State::consistent
counterexample to induction:
  pre-state:
    rm_state = {r0 -> Committed, r1 -> Working}
  step: State::decide(r1)
    rm_state[r1] = Aborted
triage: pre-state is unreachable within 6 steps (strengthen \`inductive\`)`,
      },
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Look at the pre-state the solver chose: `{r0 -> Committed, r1 -> Working}`. Can you ever reach a state where `r0` is `Committed` while `r1` is still `Working`?'],
      a: [
        'No,',
        'because `can_commit` required `r1` to be `Prepared` before `r0` could commit. Triage told the exact truth about *that* specific pre-state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['How do we rule out `{r0 -> Committed, r1 -> Working}` without repeating the whole `unbounded` model?'],
      a: [
        'Inherit from `..unbounded;` and add `no_working_after_commit` to `inductive = [...]`:',
      ],
      aCode: {
        look: 'editor',
        text: `fn no_working_after_commit(self) -> Bool {
    all rm1: RM, rm2: RM {
        self.rm_state[rm1] == Committed
            ==> self.rm_state[rm2] != Working
    }
}

model strengthened {
    ..unbounded;
    inductive = [
        State::consistent,
        State::no_working_after_commit,
    ];
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Now run `spock prove tcommit_bug.spock --model strengthened`. Where is the solver cornered?'],
      a: [
        'Onto `{r0 -> Committed, r1 -> Prepared}` — and triage immediately constructs the exact **3-step witness from `State::init` (`real bug`)**:',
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
      kind: 'rule',
      title: 'The Second Rule of Triage',
      body: [
        'Follow triage one step at a time: strengthening `inductive` either completes the proof, or corners the solver onto a genuine reachable bug.',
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
