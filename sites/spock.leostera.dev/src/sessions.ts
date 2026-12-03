/**
 * The agent loop on the landing page's right half. Every transcript is verbatim `spock 0.11.0`
 * output on `specs/tcommit.spock` (a port of TLA+'s TCommit): first with the abort guard's
 * `self.not_committed()` missing, then fixed, then against two recorded runs.
 */
import { esc } from './html.ts';

export interface Step {
  id: string;
  name: string;
  /** How the step ends, shown as a coloured mark on its tab. */
  result: { kind: 'fault' | 'triage' | 'pass'; label: string };
  caption: string;
  text: string;
}

export const STEPS: Step[] = [
  {
    id: 'check',
    name: 'Check',
    result: { kind: 'fault', label: 'invariant violated' },
    caption:
      'A draft of two-phase commit in which a resource manager can abort after another one has committed. spock check explores every reachable state and returns a shortest counterexample.',
    text: `$ spock check specs/tcommit.spock
error: invariant State::consistent is violated
  --> specs/tcommit.spock:47:8
   |
47 |     fn consistent(self) -> Bool {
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
three_rms: 32 distinct states, depth 6 (87 generated in 0.00 s)
🖖 "This design is highly illogical." — Spock`,
  },
  {
    id: 'prove',
    name: 'Prove',
    result: { kind: 'triage', label: 'real bug, reachable in 5 steps' },
    caption:
      'spock prove checks that the invariant is inductive for any number of resource managers. When it is not, triage searches for a path from init to the counterexample to induction. Here there is one, so the bug is real.',
    text: `$ spock prove specs/tcommit.spock --triage-depth 6
error: State::decide doesn't preserve State::consistent
  --> specs/tcommit.spock:47:8
   |
47 |     fn consistent(self) -> Bool {
   |        ^^^^^^^^^^
counterexample to induction:
  pre-state:
    rm_state = {r1 -> Committed, r2 -> Committed, r3 -> Prepared}
  step: State::decide(r3)
    rm_state[r3] = Aborted
triage: pre-state is reachable in 5 steps (real bug):
  1  State::init
       rm_state = {r1 -> Working, r2 -> Working, r3 -> Working}
  2  State::prepare(r2)
       rm_state[r2] = Prepared
  3  State::prepare(r1)
       rm_state[r1] = Prepared
  4  State::prepare(r3)
       rm_state[r3] = Prepared
  5  State::decide(r2)
       rm_state[r2] = Committed
  6  State::decide(r1)
       rm_state[r1] = Committed
three_rms: failed (17/18 proved, 1 failed in 0.04 s)`,
  },
  {
    id: 'fix',
    name: 'Fix',
    result: { kind: 'pass', label: 'proved for every N' },
    caption:
      'Restore the missing guard. The invariant is now inductive, and the finite model has no violations.',
    text: `@@ -36,3 +36,3 @@ impl State {
             {
-                require self.rm_state[rm] in {Working, Prepared};
+                require self.rm_state[rm] in {Working, Prepared} && self.not_committed();
                 Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }

$ spock prove specs/tcommit.spock
three_rms: proved 5/5 obligations in 0.00 s 🖖

$ spock check specs/tcommit.spock
three_rms: ok, 34 distinct states, depth 7 (94 generated in 0.00 s) 🖖`,
  },
  {
    id: 'trace',
    name: 'Trace',
    result: { kind: 'pass', label: 'run conforms, all actions covered' },
    caption:
      'spock trace checks recorded runs of the implementation against the spec. Coverage flags reject runs that never exercise an action or observe a field.',
    text: `$ spock trace specs/tcommit.spock short.ndjson --require-all-actions
three_rms: ok, a behavior matches all 4 states of short.ndjson (at most 1 candidate state, 16 generated in 0.00 s) 🖖
error: trace coverage failed:
  actions covered 1/2: missing State::decide

$ spock trace specs/tcommit.spock run.ndjson --require-all-actions --require-all-fields
three_rms: ok, a behavior matches all 7 states of run.ndjson (at most 1 candidate state, 25 generated in 0.00 s) 🖖`,
  },
];

export const GPU_RUN = `$ spock check --gpu --model two_rms specs/paxos_commit.spock
spock: checked on Metal GPU (6 words, 6b ints, jit 6.1 ms, bfs 48.7 ms)
two_rms: ok, 1,321,761 distinct states, depth 28 (15,242,979 generated in 0.13 s) 🖖`;

const KEYWORDS =
  /\b(type|struct|impl|action|fn|model|let|require|any|all|in|if|else|match|for|self|Self|true|false|use|async|await|import|from|const|test|expect)\b/g;

/** Highlights a terminal transcript line by line. */
export function paintTerminal(text: string): string {
  return text
    .split('\n')
    .map((line) => {
      const e = esc(line);
      let html: string;
      if (line.startsWith('$ ')) html = `<span class="p">$</span> <span class="cmd">${esc(line.slice(2))}</span>`;
      else if (line.startsWith('@@')) html = `<span class="d">${e}</span>`;
      else if (line.startsWith('-')) html = `<span class="del">${e}</span>`;
      else if (line.startsWith('+')) html = `<span class="add">${e}</span>`;
      else if (line.startsWith('error:')) html = `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      else if (line.startsWith('triage:')) html = `<span class="t">${e}</span>`;
      else if (line.startsWith('spock: checked on')) html = `<span class="g">${e}</span>`;
      else if (line.startsWith('🖖 "')) html = `<span class="q">${e}</span>`;
      else if (line.includes(' 🖖')) html = `<span class="ok">${e}</span>`;
      else if (/^\s*(-->|\||[0-9]+ \|)/.test(line) || /^\s+\^+$/.test(line)) html = `<span class="d">${e}</span>`;
      else html = e;
      return `<span class="l">${html}</span>`;
    })
    .join('\n');
}

/** Highlights source code: comments dim, keywords tinted. */
export function paintCode(text: string): string {
  return text
    .split('\n')
    .map((line) => {
      if (line.trimStart().startsWith('//')) return `<span class="c">${esc(line)}</span>`;
      return esc(line).replace(KEYWORDS, '<span class="k">$1</span>');
    })
    .join('\n');
}

const BOOK_KEYWORDS =
  /\b(type|struct|impl|action|fn|model|let|require|any|all|in|if|else|match|for|self|Self|true|false)\b/g;

/** The book's highlighter (`src/book/render.ts`); its classes are styled by `public/book.css`. */
export function paint(text: string, look: 'terminal' | 'editor'): string {
  return text
    .split('\n')
    .map((line) => {
      const escaped = esc(line);
      if (look === 'editor') {
        if (line.trimStart().startsWith('//')) return `<span class="c">${escaped}</span>`;
        return escaped.replace(BOOK_KEYWORDS, '<span class="k">$1</span>');
      }
      if (line.startsWith('$ ')) return `<span class="p">$</span> ${esc(line.slice(2))}`;
      if (line.startsWith('error:')) return `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      if (line.startsWith('warning:')) return `<span class="w">warning:</span>${esc(line.slice(8))}`;
      if (line.includes(' 🖖') || line.trimStart().startsWith('✓ ')) return `<span class="ok">${escaped}</span>`;
      if (/^\s*(-->|\||[0-9]+\s+\|)/.test(line)) return `<span class="d">${escaped}</span>`;
      return escaped;
    })
    .join('\n');
}
