import type { FeatureCase } from './case.ts';

// At x < n the retry arm has two positive outcomes (including self). An optional second
// scheduler choice at x=0 parks forever. Removing that arm does NOT remove the self outcome.
function ladder(n: number, park: boolean, quantifier: string, query: string, expected: boolean): FeatureCase {
  return {
    id: `retry-${quantifier.replaceAll('_', '-')}-${park ? 'park' : 'only'}-${n}`,
    feature: 'probability', size: n, expected, property: 'delivery', model: 'retry', fullStates: n + 1,
    spock: `struct State { x: 0..=${n} }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        any {
            { require self.x < ${n}; random ack in {false, true} {
                if ack { State { x: self.x + 1 } } else { self }
            } },
            { require ${park} && self.x == 0; self },
            { require self.x == ${n}; self },
        }
    }
    fn arrived(self) -> Bool { self.x == ${n} }
    fn delivery() -> Temporal { ${quantifier}(eventually(State::arrived)) }
}
model retry {
    init = State::init;
    next = State::next;
    properties = [State::delivery];
    deadlock = false;
}
`,
    other: {
      tool: 'prism',
      mdp: `mdp
module ladder
  x : [0..${n}] init 0;
  [retry] x<${n} -> 0.5:(x'=x) + 0.5:(x'=x+1);
  [park] ${park} & x=0 -> (x'=x);
  [done] x=${n} -> (x'=x);
endmodule
label "arrived" = x=${n};
`,
      query: query + '\n', choices: n + 1 + Number(park), transitions: 2 * n + 1 + Number(park),
    },
  };
}

export function mdpCases(): FeatureCase[] {
  return [
    ...[32, 512].flatMap(n => [
      ladder(n, false, 'almost_surely', 'P>=1 [ F "arrived" ]', true),
      ladder(n, true, 'almost_surely', 'P>=1 [ F "arrived" ]', false),
    ]),
    ladder(32, true, 'positively_all', 'P>0 [ F "arrived" ]', false),
    // PRISM's bounded probability syntax is universally quantified over schedulers:
    // "not all have probability <= 0" is the existential positive question.
    ladder(32, true, 'positively_exists', '!(P<=0 [ F "arrived" ])', true),
  ];
}
