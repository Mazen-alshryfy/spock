import type { FeatureCase, Target } from './case.ts';

export interface Answer {
  holds: boolean;
  states?: number;
  choices?: number;
  transitions?: number;
}

/** Refuse unknown output even when a tool (notably NuSMV or PRISM) exits zero. */
function need(condition: unknown, message: string): asserts condition {
  if (!condition) throw Error(message);
}

function one(out: string, pattern: RegExp): RegExpMatchArray {
  const matches = [...out.matchAll(pattern)];
  need(matches.length === 1, `expected one ${pattern}, found ${matches.length}`);
  return matches[0]!;
}

export function verdict(c: FeatureCase, t: Target, code: number | null, out: string): Answer {
  let answer: Answer;
  if (t === 'jit' || t === 'vm') {
    const r = JSON.parse(out);
    need(r.model === c.model && Array.isArray(r.unchecked) && r.unchecked.length === 0, 'wrong model or unchecked properties');
    const holds = r.outcome?.kind === 'ok';
    const kind = c.feature === 'words' ? 'invariant' : 'property';
    need(code === (holds ? 0 : kind === 'invariant' ? 12 : 13), 'unexpected Spock exit');
    need(holds || (r.outcome?.kind === kind && r.outcome.name === 'State::' + c.property), 'wrong Spock diagnostic');
    if (!holds && c.feature === 'probability') need(r.trace_kind === 'probability_initial', 'wrong probability evidence');
    need(Number.isSafeInteger(r.distinct) && r.distinct > 0, 'no distinct states');
    answer = { holds, states: r.distinct };
  } else if (t === 'nusmv' && c.other.tool === t) {
    need(code === 0, 'NuSMV did not finish');
    const result = one(out, /^-- (specification|invariant) [^\n]* is (true|false)\s*$/gm);
    need(result[1] === (c.feature === 'words' ? 'invariant' : 'specification'), 'wrong SMV assertion');
    answer = { holds: result[2] === 'true' };
  } else if (t === 'prism' && c.other.tool === t) {
    need(code === 0 && /Type:\s+MDP\b/.test(out) && /engine:explicit/.test(out), 'not the explicit MDP checker');
    const result = one(out, /^Result: (true|false)\s*$/gm);
    const stats = one(out, /^target=\d+, yes=(\d+), no=(\d+), maybe=(\d+)\s*$/gm);
    const count = (name: string) => Number(one(out, new RegExp('^' + name + ':\\s+(\\d+)\\b', 'gm'))[1]);
    const states = count('States'), choices = count('Choices'), transitions = count('Transitions');
    need(Number(stats[3]) === 0 && Number(stats[1]) + Number(stats[2]) === states, 'PRISM used numerical iteration');
    need(states === c.fullStates && choices === c.other.choices && transitions === c.other.transitions, 'wrong MDP support or arm count');
    answer = { holds: result[1] === 'true', states, choices, transitions };
  } else if (t === 'quint' && c.other.tool === t) {
    const counts = one(out, /^([\d,]+) states generated, ([\d,]+) distinct states found, 0 states left on queue\./gm);
    const states = Number(counts[2]!.replaceAll(',', ''));
    const complete = out.includes('[ok] No violation found') && out.includes('Model checking completed. No error has been found.');
    const wrapTrace = [...out.matchAll(/^x = (\d+)\s*$/gm)].map(m => m[1]).join(',');
    const violation = out.includes('[violation]') && out.includes('Invariant q_inv is violated') && wrapTrace === '254,255,0';
    need((code === 0 && complete && !violation) || (code === 1 && violation && !complete), 'incomplete TLC search or wrong counterexample');
    answer = { holds: complete, states };
  } else {
    throw Error(`no ${t} port of ${c.id}`);
  }

  need(answer.holds === c.expected, `expected ${c.expected}, got ${answer.holds}`);
  if (answer.holds && answer.states !== undefined && c.fullStates !== undefined) {
    need(answer.states === c.fullStates, `expected ${c.fullStates} reachable states, got ${answer.states}`);
  }
  return answer;
}
