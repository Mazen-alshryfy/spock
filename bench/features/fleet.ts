import type { FeatureCase } from './case.ts';

// Independent sites recover in any order. The graph is the powerset of repairable sites:
// unlike the short chains this tests an explicitly large state space with a compact BDD.
function recovery(sites: number, missing: boolean): FeatureCase {
  const repairable = sites - Number(missing);
  const flags = Array.from({ length: sites }, (_, i) => 'up' + i);
  const healthy = flags.join(' & '), finished = flags.slice(0, repairable).join(' & ');
  const repair = flags.slice(0, repairable).map((f, i) => `(!${f} & pick = ${i})`).join(' | ');
  return {
    id: `fleet-${missing ? 'offline' : 'repair'}-${sites}`, feature: 'branching', size: sites,
    model: 'fleet', property: 'recoverable', expected: !missing, fullStates: 2 ** repairable,
    spock: `struct State { up: Set<Int> }
impl State {
    action init() -> State { State { up: {} } }
    action next(self) -> State {
        any {
            any site in 0..${repairable} {
                require !(site in self.up);
                State { up: self.up | {site} }
            },
            { require self.up.len() == ${repairable}; self },
        }
    }
    fn healthy(self) -> Bool { self.up.len() == ${sites} }
    fn recoverable() -> Temporal { always_branch(possibly(State::healthy)) }
}
model fleet {
    init = State::init;
    next = State::next;
    properties = [State::recoverable];
    deadlock = false;
}
`,
    other: { tool: 'nusmv', smv: `MODULE main
IVAR pick : 0..${repairable - 1};
VAR
${flags.map(f => '  ' + f + ' : boolean;').join('\n')}
ASSIGN
${flags.map((f, i) => `  init(${f}) := FALSE;\n  next(${f}) := ${i < repairable ? f + ' | (pick = ' + i + ')' : f};`).join('\n')}
TRANS (${finished}) | (${repair})
CTLSPEC AG EF (${healthy});
` },
  };
}

export function fleetCases(): FeatureCase[] {
  return [recovery(8, false), recovery(8, true), recovery(14, false)];
}
