import test from 'node:test';
import assert from 'node:assert/strict';
import { mdpCases } from './mdp.ts';
import { quintCases } from './quint.ts';
import { smvCases } from './smv.ts';
import { verdict } from './verdict.ts';

test('a transport success, unchecked assertion, or unrelated failure never agrees', () => {
  const c = mdpCases()[1]!;
  const json = { model: c.model, unchecked: [], distinct: 33, outcome: { kind: 'property', name: 'State::delivery' }, trace_kind: 'probability_initial' };
  assert.equal(verdict(c, 'jit', 13, JSON.stringify(json)).holds, false);
  for (const change of [{ unchecked: [c.property] }, { outcome: { kind: 'property', name: 'State::wrong' } }, { trace_kind: null }]) {
    assert.throws(() => verdict(c, 'vm', 13, JSON.stringify({ ...json, ...change })));
  }
  assert.throws(() => verdict(c, 'jit', 0, JSON.stringify(json)));
  const smv = smvCases()[0]!;
  assert.throws(() => verdict(smv, 'nusmv', 0, 'no result'));
  assert.throws(() => verdict(smv, 'nusmv', 0, '-- specification EF goal is true\n-- specification EF goal is false\n'));
});

test('PRISM must classify the entire expected MDP with graph precomputation', () => {
  const c = mdpCases()[1]!;
  const text = 'Type: MDP\nengine:explicit\nStates: 33 (1 initial)\nChoices: 34\nTransitions: 66\ntarget=1, yes=32, no=1, maybe=0\nResult: false\n';
  assert.deepEqual(verdict(c, 'prism', 0, text), { holds: false, states: 33, choices: 34, transitions: 66 });
  for (const [before, after] of [['maybe=0', 'maybe=1'], ['Choices: 34', 'Choices: 33'], ['yes=32', 'yes=0'], ['Result: false', 'Result: true']]) {
    assert.throws(() => verdict(c, 'prism', 0, text.replace(before!, after!)));
  }
});

test('Quint errors and sampled results do not substitute for finite TLC checking', () => {
  const [ok, bad] = quintCases();
  assert.throws(() => verdict(ok!, 'quint', 0, '[ok] No violation found'));
  const text = 'Invariant q_inv is violated\nx = 254\nx = 255\nx = 0\n3 states generated, 3 distinct states found, 0 states left on queue.\n[violation] Found an issue';
  assert.equal(verdict(bad!, 'quint', 1, text).holds, false);
  assert.throws(() => verdict(bad!, 'quint', 1, text.replace('x = 255', 'x = 200')));
});
