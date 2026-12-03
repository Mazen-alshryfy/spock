/**
 * Interactive 4-stage hill-climbing workbench: one real spec (`specs/tcommit.spock`) and
 * verbatim `spock 0.11.0` outputs across GPU/CPU checking, inductive proving with CTI triage,
 * and coverage-gated production trace conformance.
 */
import { esc } from './html.ts';

export interface Session {
  id: string;
  step: string;
  tag: string;
  tagKind: 'human' | 'gpu' | 'agent' | 'pass';
  title: string;
  meta: string;
  look: 'terminal' | 'editor';
  name: string;
  caption: string;
  text: string;
}

export const SESSIONS: Session[] = [
  {
    id: 'spec',
    step: '01 · SPEC',
    tag: 'Human reviews ~40 lines',
    tagKind: 'human',
    title: 'specs/tcommit.spock',
    meta: 'Typed TLA · static types & actions',
    look: 'editor',
    name: 'Write one typed spec',
    caption: 'Rust-like syntax meets TLA+ actions — structs, sums, sets, maps, and invariants.',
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
        all a: RM, b: RM {
            !(self.rm_state[a] == Aborted && self.rm_state[b] == Committed)
        }
    }
}`,
  },
  {
    id: 'check',
    step: '02 · CHECK',
    tag: 'CPU Cranelift + Exact GPU',
    tagKind: 'gpu',
    title: 'spock check --gpu',
    meta: 'Metal 3.2 & CUDA/PTX · 0% collisions',
    look: 'terminal',
    name: 'Exhaustive exact search',
    caption: 'Cranelift CPU + exact-state Metal/CUDA GPU BFS with shortest counterexamples.',
    text: `$ spock check --gpu --model two_rms specs/paxos_commit.spock
spock: checked on CUDA GPU (6 words, 6b ints, jit 34.8 ms, bfs 22.4 ms)
two_rms: ok, 1,321,761 distinct states, depth 28 (15,242,979 generated in 0.40 s) 🖖

$ spock check --gpu --model small specs/key_value_store.spock
spock: checked on Metal GPU (1 word, 3b ints, jit 591.5 ms, bfs 106.2 ms)
small: ok, 3,409,605 distinct states, depth 23 (56,349,379 generated in 0.83 s) 🖖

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
    step: '03 · PROVE',
    tag: 'EPR + Z3/cvc5 + Triage',
    tagKind: 'agent',
    title: 'spock prove --triage-depth 6',
    meta: 'Unbounded ∀N · well-definedness guarded',
    look: 'terminal',
    name: 'Prove for all N',
    caption: 'Pure-Rust EPR + Z3/cvc5 inductive proofs with automatic CTI reachability triage.',
    text: `$ spock prove specs/tcommit.spock --model three_rms --no-cache
three_rms: proved 5/5 obligations in 0.00 s 🖖

$ spock prove specs/bakery.spock --model two_procs --no-cache
two_procs: proved 777/777 obligations in 0.49 s 🖖

$ spock prove specs/bakery.spock --model two_procs
two_procs: proved 777/777 obligations in 0.03 s 🖖

$ spock prove buggy_tcommit.spock --triage-depth 6
error: State::consistent is not preserved by State::decide
  triage: REAL BUG — reachable from State::init in 5 steps:
   1  State::init      rm_state = {r1 -> Working, r2 -> Working}
   2  State::prepare   rm_state[r1] = Prepared
   3  State::prepare   rm_state[r2] = Prepared
   4  State::decide    rm_state[r1] = Committed
   5  State::decide    rm_state[r2] = Aborted   // violates consistent!`,
  },
  {
    id: 'trace',
    step: '04 · TRACE',
    tag: 'Verified code',
    tagKind: 'pass',
    title: 'spock trace + coverage gates',
    meta: 'Rust cargo test · Vitest / Cloudflare Workers',
    look: 'terminal',
    name: 'Validate real code',
    caption: 'Replay real Rust tracing and TypeScript/Workers traces with anti-gaming coverage gates.',
    text: `$ spock trace specs/tcommit.spock --model three_rms run.ndjson \\
    --require-all-actions --require-all-fields
three_rms: ok, a behavior matches all 5 states of run.ndjson (at most 1 candidate state, 22 generated in 0.00 s) 🖖
  actions: 3/3 covered (init, prepare, decide)
  fields:  1/1 covered (rm_state)

$ cargo test coordinator_conforms_to_tcommit
running 1 test
test coordinator_conforms_to_tcommit ... ok

$ vitest run
 ✓ tests/tcommit.test.ts (1 test) 18ms
   ✓ coordinator trace conforms to specs/tcommit.spock (all actions & fields covered)`,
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
      if (line.startsWith('spock: checked on ')) return `<span class="gpu">${escaped}</span>`;
      if (line.startsWith('error:')) {
        return `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      }
      if (line.trimStart().startsWith('triage: REAL BUG')) {
        return `<span class="w">${escaped}</span>`;
      }
      if (line.startsWith('warning:')) {
        return `<span class="w">warning:</span>${esc(line.slice(8))}`;
      }
      if (
        line.includes(' 🖖') ||
        line.trimStart().startsWith('✓ ') ||
        line.includes('... ok')
      ) {
        return `<span class="ok">${escaped}</span>`;
      }
      if (/^\s*(-->|\||[0-9]+\s+\|)/.test(line)) return `<span class="d">${escaped}</span>`;
      return escaped;
    })
    .join('\n');
}
