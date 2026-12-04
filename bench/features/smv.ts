import type { FeatureCase } from "./case.ts";

// Two sizes per workload; the largest word workload makes one full 8-bit turn.
const SIZES = [12, 256];
const MODEL = "bench";
const PROPERTY = "holds";

function model(check: "properties" | "invariants", negative: boolean): string {
  const kind = check === "properties" ? "property" : "invariant";
  return `model ${MODEL} {
    init = State::init;
    next = State::next;
    deadlock = false;
    ${check} = [State::${PROPERTY}];${negative ? `\n    expect = ${kind}(State::${PROPERTY});` : ""}
}
`;
}

/** A chain forks into either a shortcut to the goal or a second terminal with no recovery. */
function branching(size: number, expected: boolean): FeatureCase {
  const fork = Math.floor(size / 2);
  const end = expected ? size : size + 1;
  const fullStates = end + 1;
  return {
    id: `ctl-recovery-${expected ? "shortcut" : "trap"}-${size}`,
    feature: "branching", size, expected, model: MODEL, property: PROPERTY, fullStates,
    spock: `struct State { position: 0..=${end} }
impl State {
    action init() -> State { State { position: 0 } }
    action next(self) -> State {
        if self.position == ${fork} {
            any { State { position: self.position + 1 }, State { position: ${end} } }
        } else if self.position < ${size} {
            State { position: self.position + 1 }
        } else { self }
    }
    fn goal(self) -> Bool { self.position == ${size} }
    fn ${PROPERTY}() -> Temporal { always(possibly(State::goal)) }
}
${model("properties", !expected)}`,
    other: { tool: "nusmv", smv: `MODULE main
VAR position : 0..${end};
ASSIGN
  init(position) := 0;
  next(position) := case
    position = ${fork} : {${fork + 1}, ${end}};
    position < ${size} : position + 1;
    TRUE : position;
  esac;
CTLSPEC AG EF (position = ${size});
` },
  };
}

/** The goal is exactly size changes from Init; only the deadline varies in the control. */
function within(size: number, expected: boolean): FeatureCase {
  const deadline = expected ? size : size - 1;
  return {
    id: `bounded-af-${expected ? "on-time" : "late"}-${size}`,
    feature: "within", size, expected, model: MODEL, property: PROPERTY, fullStates: size + 1,
    spock: `struct State { position: 0..=${size} }
impl State {
    action init() -> State { State { position: 0 } }
    action next(self) -> State {
        if self.position < ${size} { State { position: self.position + 1 } } else { self }
    }
    fn goal(self) -> Bool { self.position == ${size} }
    fn ${PROPERTY}() -> Temporal { within(${deadline}) { inevitably(State::goal) } }
}
${model("properties", !expected)}`,
    other: { tool: "nusmv", smv: `MODULE main
VAR position : 0..${size};
ASSIGN
  init(position) := 0;
  next(position) := case
    position < ${size} : position + 1;
    TRUE : position;
  esac;
CTLSPEC ABF 0..${deadline} (position = ${size});
` },
  };
}

/** Signed and bypass histories join at Ready (2), then share a long suffix to shipment. */
function past(size: number, expected: boolean): FeatureCase {
  return {
    id: `past-signoff-${expected ? "required" : "bypass"}-${size}`,
    feature: "past", size, expected, model: MODEL, property: PROPERTY, fullStates: size + 1,
    spock: `struct State { position: 0..=${size} }
impl State {
    action init() -> State { State { position: 0 } }
    action next(self) -> State {
        ${expected ? "" : "if self.position == 0 { any { State { position: 1 }, State { position: 2 } } } else "}if self.position < ${size} {
            State { position: self.position + 1 }
        } else { self }
    }
    fn signed(self) -> Bool { self.position == 1 }
    fn shipped(self) -> Bool { self.position == ${size} }
    fn ${PROPERTY}() -> Temporal { always(State::shipped ==> once(State::signed)) }
}
${model("properties", !expected)}`,
    other: { tool: "nusmv", smv: `MODULE main
VAR position : 0..${size};
ASSIGN
  init(position) := 0;
  next(position) := case
${expected ? "" : "    position = 0 : {1, 2};\n"}    position < ${size} : position + 1;
    TRUE : position;
  esac;
LTLSPEC G ((position = ${size}) -> O (position = 1));
` },
  };
}

/** The counter reaches zero on the final increment. An Int reference doesn't share word addition. */
function words(size: number, expected: boolean): FeatureCase {
  const start = 256 - size;
  return {
    id: `word-wrap-${expected ? "modulo" : "nonzero"}-${size}`,
    feature: "words", size, expected, model: MODEL, property: PROPERTY, fullStates: size + 1,
    spock: `struct State { sent: 0..=${size}, sequence: u8 }
impl State {
    action init() -> State { State { sent: 0, sequence: ${start}u8 } }
    action next(self) -> State {
        if self.sent < ${size} {
            State { sent: self.sent + 1, sequence: self.sequence.wrapping_add(1u8) }
        } else { self }
    }
    fn ${PROPERTY}(self) -> Bool {
        ${expected ? `self.sequence.to_int() == (${start} + self.sent) % 256` : `self.sent != ${size} || self.sequence != 0u8`}
    }
}
${model("invariants", !expected)}`,
    other: { tool: "nusmv", smv: `MODULE main
VAR
  sent : 0..${size};
  sequence : unsigned word[8];
ASSIGN
  init(sent) := 0;
  init(sequence) := 0ud8_${start};
  next(sent) := case
    sent < ${size} : sent + 1;
    TRUE : sent;
  esac;
  next(sequence) := case
    sent < ${size} : sequence + 0ud8_1;
    TRUE : sequence;
  esac;
INVARSPEC ${expected ? `toint(sequence) = (${start} + sent) mod 256` : `(sent != ${size}) | (sequence != 0ud8_0)`};
` },
  };
}

export function smvCases(): FeatureCase[] {
  return [branching, within, past, words].flatMap((make) =>
    SIZES.flatMap((size) => [make(size, true), make(size, false)]),
  );
}
