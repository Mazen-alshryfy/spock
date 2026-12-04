import type { FeatureCase } from './case.ts';

// Quint's int + explicit wrap has the same reachable graph as Spock's wrapping u8 here.
// This is a safety comparison, not evidence that Quint implements native machine words.
export function quintCases(): FeatureCase[] {
  return [true, false].map(expected => {
    const property = expected ? 'byte_range' : 'no_zero';
    return {
      id: `quint-byte-${expected ? 'range' : 'no-zero'}`, feature: 'words',
      size: 256, model: 'packet', property, expected, fullStates: 256,
      spock: `struct State { x: u8 }
impl State {
    action init() -> State { State { x: 254u8 } }
    action step(self) -> State { State { x: self.x.wrapping_add(1u8) } }
    fn byte_range(self) -> Bool { self.x >= 0u8 && self.x <= 255u8 }
    fn no_zero(self) -> Bool { self.x != 0u8 }
}
model packet {
    init = State::init;
    next = State::step;
    invariants = [State::${property}];
    deadlock = false;
}
`,
      other: {
        tool: 'quint', invariant: property,
        quint: `module byte {
  var x: int
  action init = x' = 254
  action step = x' = (if (x < 255) x + 1 else 0)
  val byte_range = x >= 0 and x <= 255
  val no_zero = x != 0
}
`,
      },
    };
  });
}
