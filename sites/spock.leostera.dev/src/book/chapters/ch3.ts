import type { Chapter } from '../types.ts';

const JUGS_SPEC = `// Die Hard 3: with a 3-gallon jug and a 5-gallon jug, measure out 4 gallons.

struct State {
    big: 0..=5,
    small: 0..=3,
}

fn min(a: Int, b: Int) -> Int {
    if a < b { a } else { b }
}

impl State {
    action init() -> State {
        State { big: 0, small: 0 }
    }

    action fill_small(self) -> State {
        Self { ..self, small: 3 }
    }

    action fill_big(self) -> State {
        Self { ..self, big: 5 }
    }

    action empty_small(self) -> State {
        Self { ..self, small: 0 }
    }

    action empty_big(self) -> State {
        Self { ..self, big: 0 }
    }

    action small_into_big(self) -> State {
        let big = min(self.big + self.small, 5);
        State { big, small: self.small - (big - self.big) }
    }

    action big_into_small(self) -> State {
        let small = min(self.big + self.small, 3);
        State { big: self.big - (small - self.small), small }
    }

    action next(self) -> State {
        any {
            self.fill_small(),
            self.fill_big(),
            self.empty_small(),
            self.empty_big(),
            self.small_into_big(),
            self.big_into_small(),
        }
    }

    fn not_solved(self) -> Bool {
        self.big != 4
    }
}

model die_hard {
    init = State::init;
    next = State::next;
    invariants = [State::not_solved];
}`;

const SWITCH_DEADLOCK = `// A switch that stops after 3 presses, without telling the model it is allowed to stop.

type Light = | Off | On

struct State {
    light: Light,
    presses: 0..=3,
}

impl State {
    action init() -> State {
        State { light: Off, presses: 0 }
    }

    action press(self) -> State {
        require self.presses < 3;
        let light = match self.light { Off => On, On => Off };
        Self { ..self, light, presses: self.presses + 1 }
    }

    action next(self) -> State {
        self.press()
    }
}

model switch {
    init = State::init;
    next = State::next;
}`;

export const ch3: Chapter = {
  number: 3,
  slug: '3-jugs-and-dead-ends',
  title: 'Jugs, Breadcrumbs, and Dead Ends',
  subtitle: 'BFS exploration, invariants, shortest counterexamples, deadlocks, and exact states',
  summary:
    'See how Spock explores every reachable world layer by layer, solves the Die Hard water-jug puzzle by breaking an invariant, catches unexpected deadlocks, and never loses a state to fingerprint collisions.',
  epigraph: {
    quote: 'To find the shortest way into trouble, look at every state one step away before looking two steps away.',
    by: 'Breadth-First Search',
  },
  blocks: [
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'You are standing at a fountain with a 5-gallon jug (`big`) and a 3-gallon jug (`small`). Both start empty. You need **4 gallons** in the big jug.',
        'Wait — a model checker checks *invariants* (things that are always true). How can we trick Spock into *solving a puzzle* for us?',
      ],
      choices: [
        {
          label: 'Write an invariant `not_solved` claiming `self.big != 4` — and let the counterexample be the solution!',
          correct: true,
        },
        {
          label: 'Write an invariant `solved` claiming `self.big == 4`.',
          hint: 'Think! `State::init` starts with `big = 0`, so `self.big == 4` would fail right on state 1 before you even touch a jug!',
        },
        {
          label: 'You can’t — model checkers only find bugs, never solutions.',
          hint: 'A solution to a puzzle *is* just a path to a target state! Claiming "the target is unreachable" turns the checker into a puzzle solver.',
        },
      ],
      a: [
        '**Claim `fn not_solved(self) -> Bool { self.big != 4 }`!**',
        'You dare Spock: *"I bet the big jug can never hold 4 gallons."* Spock tries every way of filling, emptying, and pouring, proves you wrong, and hands back the **exact sequence of pours** as a counterexample.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: [
        'Look at `jugs.spock` below. Notice each of the 6 moves (`fill_small`, `fill_big`, `empty_small`, `empty_big`, `small_into_big`, `big_into_small`) is its own named action called from `next`.',
        'Why bother naming each move instead of writing all 6 expressions anonymously inside `next`?',
      ],
      qCode: {
        look: 'editor',
        title: 'jugs.spock',
        text: JUGS_SPEC,
      },
      choices: [
        {
          label: 'Spock labels every step in a counterexample with the innermost tail-called action name — making traces read like a recipe.',
          correct: true,
        },
        {
          label: 'Spock forbids anonymous blocks `{ ... }` inside `any`.',
          hint: 'Anonymous blocks inside `any` are totally allowed — they just all get labeled `State::next` in the trace, which is much harder to read.',
        },
        {
          label: 'Naming actions makes the state space smaller.',
          hint: 'The reachable states are identical! Giving each move a name makes counterexamples and runtime traces immediately legible.',
        },
      ],
      a: [
        '**Because Spock prints the innermost action name on every step of a counterexample!**',
        'Look how readable the solution becomes when each pour has a name:',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check jugs.spock',
        text: `$ spock check jugs.spock --no-cache
error: invariant State::not_solved is violated
  --> jugs.spock:54:8
   |
54 |     fn not_solved(self) -> Bool {
   |        ^^^^^^^^^^
a shortest behavior to a state that violates it, 7 states:
  1  State::init
       big = 0
       small = 0
  2  State::fill_big
       big = 5
  3  State::big_into_small
       big = 2
       small = 3
  4  State::empty_small
       small = 0
  5  State::big_into_small
       big = 0
       small = 2
  6  State::fill_big
       big = 5
  7  State::big_into_small
       big = 4
       small = 3
die_hard: 14 distinct states, depth 7 (73 generated in 0.01 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: [
        'Notice that there is *another* way to measure 4 gallons (starting with `fill_small` instead of `fill_big`), and it takes 9 states instead of 7.',
        'Why did Spock hand us the **7-state** solution, and never a 9-state or 900-state wandering loop?',
      ],
      choices: [
        {
          label: 'Because `spock check` explores the state graph with Breadth-First Search (BFS), layer by layer.',
          correct: true,
        },
        {
          label: 'Because `fill_big` was listed before `fill_small` in `next`.',
          hint: 'Look at `next`: `fill_small` is actually listed *first*! Yet Spock still returned the shorter `fill_big` path because BFS finishes all depth-7 states before ever checking depth-8.',
        },
        {
          label: 'Because Spock tries 1,000 random walks and keeps the shortest.',
          hint: 'There is no randomness here: BFS is exhaustive and deterministic, so the *first* bad state it meets is guaranteed to be at minimum depth.',
        },
      ],
      a: [
        '**Because `spock check` uses Breadth-First Search (BFS)!**',
        'It checks every state at depth 1, then every new state at depth 2, then depth 3, and so on. The first violation it hits is guaranteed to be a **shortest possible** counterexample — which is why real protocol bugs show up as crisp 4- or 6-step diffs instead of 200-step spaghetti.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: [
        'Look at the summary line at the bottom of `jugs.spock`:',
        '`die_hard: 14 distinct states, depth 7 (73 generated in 0.01 s)`',
        'Why did Spock *generate* 73 states when there were only 14 *distinct* ones?',
      ],
      choices: [
        {
          label: 'Many actions lead back to a state Spock already visited (like emptying an already empty jug); it deduplicates them and only explores each distinct state once.',
          correct: true,
        },
        {
          label: 'The other 59 states failed `State`’s range checks.',
          hint: 'If any state had violated a range check, Spock would have stopped and reported a range violation!',
        },
        {
          label: 'Spock ran the check 5 times to be sure.',
          hint: 'Once is enough! Each state has 6 actions, so 14 states easily produce 73 candidate transitions, most of which land on already-seen `(big, small)` pairs.',
        },
      ],
      a: [
        '**Because many steps loop back to states we have already seen!**',
        'Every time `next` produces a successor, Spock asks: *"Have I seen this exact state before?"* If yes, it skips exploring it again. That is why a system with infinite loops (like filling and emptying jugs forever) still finishes checking in 0.01 seconds.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'Speaking of *"Have I seen this exact state before?"*: some model checkers (like TLC by default) save memory by storing only a 64-bit hash *fingerprint* of each state, rather than the state itself.',
        'What does Spock store instead, and why?',
      ],
      choices: [
        {
          label: 'Spock stores canonicalized **exact states**, so two different states can never collide and quietly hide a bug.',
          correct: true,
        },
        {
          label: 'Spock stores 32-bit fingerprints so it fits in L1 cache.',
          hint: '32-bit fingerprints would collide after only ~65,000 states (the birthday paradox)! Spock refuses lossy fingerprints altogether.',
        },
        {
          label: 'Spock doesn’t store visited states at all — it only checks trees.',
          hint: 'Without a visited set, `jugs.spock` would loop forever (`fill_big → empty_big → fill_big → ...`)!',
        },
      ],
      a: [
        '**Exact canonical states — never lossy fingerprints!**',
        'If two distinct states ever shared a 64-bit fingerprint, a checker could wrongly think "seen it!" and skip the one branch containing a bug. Spock compiles your spec to native machine code via Cranelift and deduplicates **bit-exact** canonical states, giving you zero collision risk at millions of states per second.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: [
        'Now remember our light switch from Chapter 1, right after we added `require self.presses < 3;` — *before* we added `terminal = State::worn_out;`?',
        'What does `spock check` say when a reachable state has **no enabled action**?',
      ],
      qCode: {
        look: 'editor',
        title: 'switch_deadlock.spock',
        text: SWITCH_DEADLOCK,
      },
      choices: [
        {
          label: 'It reports `error: deadlock` (exit 11) and prints a shortest path to the stuck state.',
          correct: true,
        },
        {
          label: 'It says `ok`, because stopping quietly is fine by default.',
          hint: 'In a distributed protocol, getting stuck with no possible move is usually a serious bug! So Spock checks for deadlocks *by default*.',
        },
        {
          label: 'It loops on the stuck state forever until it runs out of memory.',
          hint: 'No — a state with zero successors is noticed immediately on that very state.',
        },
      ],
      a: [
        '**`error: deadlock` (exit code 11)!**',
        'By default, Spock assumes your system should always have *some* next step. When a state has zero enabled actions, Spock prints the shortest trace to that dead end:',
      ],
      aCode: {
        look: 'terminal',
        title: 'spock check switch_deadlock.spock',
        text: `$ spock check switch_deadlock.spock --no-cache
error: deadlock
a shortest behavior to a state with no successor, 4 states:
  1  State::init
       light = Off
       presses = 0
  2  State::press
       light = On
       presses = 1
  3  State::press
       light = Off
       presses = 2
  4  State::press
       light = On
       presses = 3
switch: 4 distinct states, depth 4 (4 generated in 0.00 s)`,
      },
    },
    {
      kind: 'qa',
      id: 'f7',
      q: [
        'When a system *is* supposed to finish cleanly (like a switch wearing out at `presses == 3`, or all jobs being done), you have two options in your `model`:',
        '`terminal = State::worn_out;` versus `deadlock = false;`',
        'Why is `terminal = State::worn_out;` usually safer than `deadlock = false;`?',
      ],
      choices: [
        {
          label: '`terminal` permits stopping *only* in valid finished states, so an accidental deadlock halfway through still fails!',
          correct: true,
        },
        {
          label: '`deadlock = false;` also turns off all `invariants`.',
          hint: 'No, `invariants` always run! The difference is strictly about *which* states are allowed to have zero outgoing steps.',
        },
        {
          label: 'They do the exact same thing; `terminal` is just newer syntax.',
          hint: 'Not at all! `deadlock = false;` silences *every* dead end, whereas `terminal = State::is_done;` catches unexpected dead ends while accepting valid completion.',
        },
      ],
      a: [
        '**`terminal` lets valid finished states stop while still catching accidental deadlocks!**',
        'Use `terminal = State::is_done;` whenever your protocol has a clear notion of "done" — and reach for `deadlock = false;` only when *any* state is legitimately allowed to stop (or in unbounded `spock prove` models).',
      ],
    },
    {
      kind: 'interlude',
      heading: 'Now go get a biscuit and a mug of tea.',
      note: 'You already know states, actions, invariants, BFS, and deadlocks. Let them settle for a minute before we open the toolbox of sets and maps.',
      reserve: 'This space reserved for biscuit crumbs.',
    },
    {
      kind: 'law',
      title: 'The Law of Invariants',
      body: [
        'An invariant is a promise about every reachable state. Check a tiny model first: breadth-first search finds a shortest counterexample to any broken promise in milliseconds.',
        'And never trust a green check you have not seen turn red — break a guard on purpose to prove your invariant has teeth.',
      ],
    },
  ],
  files: [
    { filename: 'jugs.spock', content: JUGS_SPEC },
    { filename: 'switch_deadlock.spock', content: SWITCH_DEADLOCK },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'jugs.spock',
      expectExit: 12,
      expectContains: [
        'invariant State::not_solved is violated',
        '7 states:',
        'State::fill_big',
        'State::big_into_small',
        '14 distinct states, depth 7 (73 generated',
      ],
    },
    {
      command: 'check',
      specFile: 'switch_deadlock.spock',
      expectExit: 11,
      expectContains: [
        'error: deadlock',
        '4 distinct states, depth 4 (4 generated',
      ],
    },
  ],
};
