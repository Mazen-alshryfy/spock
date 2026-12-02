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
  subtitle: 'Two-Phase Commit end to end — check, EPR proof, and breaking guards on purpose',
  summary:
    'Put every idea together on a real distributed protocol: write tcommit.spock, check three_rms, prove unbounded in 0.00 s via pure-Rust EPR, then delete a guard and watch CTI triage hunt down the real bug.',
  epigraph: {
    quote: 'Either every database shard commits the transaction, or none of them does.',
    by: 'Two-Phase Commit',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'Three kitchen stations (`r1`, `r2`, `r3`) are preparing one shared banquet — or in distributed systems, three **resource managers** (`type RM;`) are executing one distributed transaction.',
        'Each resource manager moves through four lifecycle states: `Working`, `Prepared`, `Committed`, or `Aborted`.',
        'What is the single safety promise (`consistent`) of Two-Phase Commit?',
      ],
      choices: [
        {
          label: 'No two resource managers ever disagree on the outcome: never one `Aborted` while another is `Committed`.',
          correct: true,
        },
        {
          label: 'Every resource manager is always in the exact same `RMState` at every step.',
          hint: 'Too strong! In a distributed system, one node prepares or commits one step *before* the others do. What must never happen is a split decision: one `Committed` and another `Aborted`.',
        },
        {
          label: 'Every transaction always reaches `Committed`.',
          hint: 'Aborting is totally allowed when a node isn’t ready! The safety rule is agreement: commit together, or abort together.',
        },
      ],
      a: [
        '**Never one `Aborted` while another is `Committed`!**',
        'In Spock, that entire distributed agreement property is three clean lines:',
      ],
      aCode: {
        look: 'editor',
        title: 'consistent.spock',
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
        'Read the complete specification of `tcommit.spock` below.',
        'Look at the two guards inside `decide(self, rm)`:',
        '- To `Committed`: `self.rm_state[rm] == Prepared && self.can_commit()`',
        '- To `Aborted`: `self.rm_state[rm] in {Working, Prepared} && self.not_committed()`',
        'Why does `can_commit` allow every other `rm` to be `Prepared || Committed`, instead of only `Prepared`?',
      ],
      qCode: {
        look: 'editor',
        title: 'tcommit.spock',
        text: TCOMMIT_SPEC,
      },
      choices: [
        {
          label: 'Because once `r1` commits, `r1`’s state changes from `Prepared` to `Committed` — and `r2` and `r3` still need `can_commit()` to stay true so *they* can commit too!',
          correct: true,
        },
        {
          label: 'Because a node can jump straight from `Working` to `Committed`.',
          hint: 'Look at `can_commit`! It allows `Prepared` or `Committed`, never `Working` — and `decide` also requires `self.rm_state[rm] == Prepared`.',
        },
        {
          label: 'It’s redundant; `Prepared` alone would work identically.',
          hint: 'Trace it! As soon as `r1` commits, `self.rm_state[r1]` is `Committed`, no longer `Prepared`. Without `|| self.rm_state[rm] == Committed`, `r2` could never commit after `r1`!',
        },
      ],
      a: [
        '**So that after the first node commits, the remaining `Prepared` nodes can still commit too!**',
        'Every `rm` must finish `prepare` first; once all are `Prepared`, they commit one by one, each seeing every peer as `Prepared` or already `Committed`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Look at the bottom of `tcommit.spock`. There are two models:',
        '- `three_rms` binds `type RM = {r1, r2, r3};`',
        '- `unbounded` leaves `type RM;` completely **unbound**!',
        'What happens when we run `spock check --model three_rms` and `spock prove --model unbounded`?',
      ],
      choices: [
        {
          label: '`three_rms` explores all `34` distinct states (`94` generated) in `0.01 s`, and `unbounded` proves `5/5` obligations for **all `N >= 1`** resource managers in `0.00 s`!',
          correct: true,
        },
        {
          label: '`unbounded` fails to parse because `RM` has no atoms.',
          hint: 'Leaving an abstract `type RM;` unbound is *how* you tell `spock prove` (and `spock test`) to prove a model for every finite size `N` at once!',
        },
        {
          label: '`unbounded` fails induction because `consistent` isn’t inductive.',
          hint: 'Surprise! Check consecution of `consistent`: can anyone commit if someone is `Aborted`? No (`can_commit` forbids `Aborted`). Can anyone abort if someone is `Committed`? No (`not_committed` forbids `Committed`). Here `consistent` *is* already inductive!',
        },
      ],
      a: [
        '**Both pass — and `unbounded` proves all `N >= 1` resource managers in `0.00 s`!**',
        'Even better: because `tcommit` falls inside the decidable **EPR** (*Effectively Propositional*) fragment of first-order logic, Spock discharges all 5 obligations directly inside its built-in pure-Rust EPR/CDCL solver — without even spawning Z3!',
      ],
      aCode: {
        look: 'terminal',
        title: 'check & prove tcommit.spock',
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
        'Now obey the Law of Invariants: **break it on purpose!**',
        'Suppose a hurried engineer thinks *"if `rm` is still `Working` or `Prepared`, surely nobody committed yet"* and deletes `&& self.not_committed()` from the abort branch (`tcommit_bug.spock`).',
        'Wait — IS that engineer right? Can a node be `Prepared` while another node is already `Committed`?',
      ],
      qCode: {
        look: 'editor',
        title: 'tcommit_bug.spock (excerpt)',
        text: `{
    // Bug: forgot \`&& self.not_committed()\`!
    require self.rm_state[rm] in {Working, Prepared};
    Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
}`,
      },
      choices: [
        {
          label: 'Yes! Once all nodes are `Prepared`, `r1` can commit while `r2` is still `Prepared` — and without `not_committed()`, `r2` can then abort!',
          correct: true,
        },
        {
          label: 'No! All nodes commit at the exact same instant.',
          hint: 'Remember: `action next` picks *one* `rm` per step (`any rm: RM`). So `r1` commits on step 5 while `r2` is still `Prepared`!',
        },
        {
          label: 'Only if a node is `Working` when another commits.',
          hint: 'A node can’t be `Working` after another commits (because `can_commit` required everyone to be `Prepared` first) — *but* a peer CAN still be `Prepared`!',
        },
      ],
      a: [
        '**Yes — `r2` is still `Prepared` right after `r1` commits, so `r2` can now abort and split the transaction!**',
        '`spock check tcommit_bug.spock --model three_rms` finds the exact 6-state bug immediately:',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check tcommit_bug.spock --model three_rms',
        text: `$ spock check tcommit_bug.spock --model three_rms --no-cache
error: invariant State::consistent is violated
  --> tcommit_bug.spock:49:8
   |
49 |     fn consistent(self) -> Bool {
   |        ^^^^^^^^^^
a shortest behavior to a state that violates it, 6 states:
  1  State::init
       rm_state = {r1 -> Working, r2 -> Working, r3 -> Working}
  2  State::prepare(r1)
       rm_state[r1] = Prepared
  3  State::prepare(r2)
       rm_state[r2] = Prepared
  4  State::prepare(r3)
       rm_state[r3] = Prepared
  5  State::decide(r1)
       rm_state[r1] = Committed
  6  State::decide(r2)
       rm_state[r2] = Aborted
three_rms: 32 distinct states, depth 6 (87 generated in 0.00 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'Now watch something fascinating happen when we run `spock prove tcommit_bug.spock --model unbounded` *without* any extra `inductive` invariant!',
        'Look at the CTI the prover picks first:',
        '`pre-state: rm_state = {r0 -> Committed, r1 -> Working}`',
        '`step: State::decide(r1) -> rm_state[r1] = Aborted`',
        'Why did triage say `pre-state is unreachable within 6 steps (strengthen inductive)` even though we *know* the protocol has a real bug?!',
      ],
      qCode: {
        look: 'terminal',
        title: 'spock prove tcommit_bug.spock --model unbounded',
        text: `$ spock prove tcommit_bug.spock --model unbounded --no-cache
error: State::decide doesn't preserve State::consistent
counterexample to induction:
  pre-state:
    rm_state = {r0 -> Committed, r1 -> Working}
  step: State::decide(r1)
    rm_state[r1] = Aborted
triage: pre-state is unreachable within 6 steps (strengthen \`inductive\`)`,
      },
      choices: [
        {
          label: 'Because the solver happened to pick `{r0 -> Committed, r1 -> Working}` — and THAT specific pre-state really *is* unreachable (`r0` couldn’t commit while `r1` was `Working`).',
          correct: true,
        },
        {
          label: 'Because triage is broken and missed the bug.',
          hint: 'Look closely at the pre-state `{r0 -> Committed, r1 -> Working}`! Can you EVER reach a state where `r0` is `Committed` and `r1` is `Working`? No — `can_commit` required `r1` to be `Prepared` first! Triage told the exact truth about *that* pre-state.',
        },
        {
          label: 'Because 6 steps isn’t enough to reach the bug.',
          hint: 'With 2 nodes (`r0`, `r1`), the reachable bug takes only 3 steps (`prepare(r0)`, `prepare(r1)`, `decide(r0)`). The issue is that `{r0 -> Committed, r1 -> Working}` isn’t reachable in *any* number of steps!',
        },
      ],
      a: [
        '**Because the solver picked an unreachable pre-state (`r1 -> Working`), and triage answered truthfully about that exact pre-state!**',
        'That happens all the time in real proofs! Follow triage’s advice one step: teach `inductive` that once anyone is `Committed`, nobody is still `Working` (`no_working_after_commit`):',
      ],
      aCode: {
        look: 'editor',
        title: 'strengthened model',
        text: `fn no_working_after_commit(self) -> Bool {
    all rm1: RM, rm2: RM {
        self.rm_state[rm1] == Committed ==> self.rm_state[rm2] != Working
    }
}

model strengthened {
    ..unbounded;
    inductive = [State::consistent, State::no_working_after_commit];
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Now we rule out `{r0 -> Committed, r1 -> Working}` with `model strengthened` and run `spock prove tcommit_bug.spock --model strengthened`.',
        'What does the prover find now?',
      ],
      choices: [
        {
          label: 'It is forced onto `{r0 -> Committed, r1 -> Prepared}`, and triage immediately constructs a **3-step witness from `State::init` (`real bug`)**!',
          correct: true,
        },
        {
          label: 'It proves `strengthened`, because `no_working_after_commit` fixed the bug.',
          hint: 'Strengthening an invariant never fixes a broken protocol — it just strips away fake unreachable CTIs so the *real* bug stands out in broad daylight!',
        },
        {
          label: 'It times out because there are two conjuncts in `inductive`.',
          hint: 'Spock checks conjuncts in parallel and solves this in half a second!',
        },
      ],
      a: [
        '**Bullseye — triage prints `pre-state is reachable in 3 steps (real bug)` and hands you the exact trace from `State::init`!**',
        'Notice the workflow you just experienced: *strengthening `inductive` either finishes the proof, or corners the solver onto a genuine reachable bug that triage proves for you!*',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock prove tcommit_bug.spock --model strengthened',
        text: `$ spock prove tcommit_bug.spock --model strengthened --no-cache
error: State::decide doesn't preserve State::consistent
  --> tcommit_bug.spock:49:8
   |
49 |     fn consistent(self) -> Bool {
   |        ^^^^^^^^^^
counterexample to induction:
  pre-state:
    rm_state = {r0 -> Committed, r1 -> Prepared}
  step: State::decide(r1)
    rm_state[r1] = Aborted
triage: pre-state is reachable in 3 steps (real bug):
  1  State::init
       rm_state = {r0 -> Working, r1 -> Working}
  2  State::prepare(r1)
       rm_state[r1] = Prepared
  3  State::prepare(r0)
       rm_state[r0] = Prepared
  4  State::decide(r0)
       rm_state[r0] = Committed`,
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
