/**
 * Interactive workflow tabs: one real spec (`specs/tcommit.spock`) and verbatim outputs from
 * `spock 0.8.0` across check, prove, and trace validation.
 */
import { esc } from './html.ts';

export interface Session {
  id: string;
  title: string;
  look: 'terminal' | 'editor';
  name: string;
  caption: string;
  text: string;
}

export const SESSIONS: Session[] = [
  {
    id: 'spec',
    title: 'specs/tcommit.spock',
    look: 'editor',
    name: 'A spec',
    caption: 'is a statically typed state machine with Rust-like syntax and TLA+ actions.',
    text: `// Every resource manager commits or every one aborts.
type RM;
type RMState = | Working | Prepared | Committed | Aborted

struct State { rm_state: Map<RM, RMState> }

impl State {
    action init() -> State {
        State { rm_state: { rm -> Working for rm: RM } }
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

    fn consistent(self) -> Bool {
        all a: RM, b: RM { !(self.rm_state[a] == Aborted && self.rm_state[b] == Committed) }
    }
}`,
  },
  {
    id: 'check',
    title: 'spock check',
    look: 'terminal',
    name: 'spock check',
    caption: 'compiles the spec with Cranelift and checks millions of exact states per second.',
    text: `$ spock check specs/tcommit.spock --no-cache
three_rms: ok, 34 distinct states, depth 7 (94 generated in 0.01 s) 🖖

$ spock check specs/ewd998.spock --model small --no-cache
small: ok, 1,520,618 distinct states, depth 59 (10,507,635 generated in 0.68 s) 🖖

$ spock check specs/missionaries_and_cannibals.spock --no-cache
error: invariant State::solution is violated
  --> specs/missionaries_and_cannibals.spock:55:8
   |
55 |     fn solution(self) -> Bool {
   |        ^^^^^^^^
a shortest behavior to a state that violates it, 12 states:
   1  State::init
        bank_of_boat = East
        who_is_on_bank = {East -> {m1, m2, m3, c1, c2, c3}, West -> {}}
   2  State::cross({m1, c1}, East)
        bank_of_boat = West
        who_is_on_bank[East] = {m2, m3, c2, c3}
        who_is_on_bank[West] = {m1, c1}
   ...
three_each: 61 distinct states, depth 12 (210 generated in 0.00 s)`,
  },
  {
    id: 'prove',
    title: 'spock prove',
    look: 'terminal',
    name: 'spock prove',
    caption: 'proves inductive invariants for all N with built-in EPR + Z3/cvc5 and per-VC caching.',
    text: `$ spock prove specs/tcommit.spock --model three_rms --no-cache
three_rms: proved 5/5 obligations in 0.00 s 🖖

$ spock prove specs/lock_hs.spock --model two_procs --no-cache
two_procs: proved 134/134 obligations in 0.10 s 🖖

$ spock prove specs/bakery.spock --model two_procs --no-cache
two_procs: proved 777/777 obligations in 0.89 s 🖖

$ spock prove specs/bakery.spock --model two_procs
two_procs: proved 777/777 obligations in 0.03 s 🖖`,
  },
  {
    id: 'trace',
    title: 'spock trace',
    look: 'terminal',
    name: 'spock trace',
    caption: 'checks real execution traces from Rust cargo tests and Vitest/Workers against the spec.',
    text: `$ spock trace specs/tcommit.spock --model three_rms run.ndjson
three_rms: ok, a behavior matches all 5 states of run.ndjson (at most 1 candidate state, 22 generated in 0.00 s) 🖖

$ vitest run
 ✓ tests/tcommit.test.ts (1 test) 18ms
   ✓ coordinator trace conforms to specs/tcommit.spock`,
  },
];

const KEYWORDS =
  /\b(type|struct|impl|action|fn|model|let|require|any|all|in|if|else|match|for|self|Self|true|false)\b/g;

export function paint(text: string, look: 'terminal' | 'editor'): string {
  return text
    .split('\n')
    .map((line) => {
      const escaped = esc(line);
      if (look === 'editor') {
        if (line.trimStart().startsWith('//')) return `<span class="c">${escaped}</span>`;
        return escaped.replace(KEYWORDS, '<span class="k">$1</span>');
      }
      if (line.startsWith('$ ')) return `<span class="p">$</span> ${esc(line.slice(2))}`;
      if (line.startsWith('error:')) {
        return `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      }
      if (line.startsWith('warning:')) {
        return `<span class="w">warning:</span>${esc(line.slice(8))}`;
      }
      if (line.includes(' 🖖') || line.trimStart().startsWith('✓ ')) {
        return `<span class="ok">${escaped}</span>`;
      }
      if (/^\s*(-->|\||[0-9]+\s+\|)/.test(line)) return `<span class="d">${escaped}</span>`;
      return escaped;
    })
    .join('\n');
}
