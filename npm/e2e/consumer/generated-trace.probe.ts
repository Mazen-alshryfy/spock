import type { InitEvent, State, StepEvent, TraceEvent } from "./generated-trace.js";

const stock: State = { free: 2, held: 0 };
const first = { action: "State::init", args: [], state: stock } satisfies InitEvent;
const reserved = { action: "reserve", args: [], state: { held: 1 } } satisfies StepEvent;
const cancelled = { action: "State::cancel", state: stock } satisfies StepEvent;
export const history: readonly TraceEvent[] = [first, reserved, cancelled];

// @ts-expect-error There is no send action.
export const unexpected: StepEvent = { action: "send" };
// @ts-expect-error reserve has no argument after self.
export const tooMany: StepEvent = { action: "reserve", args: [1] };
// @ts-expect-error cancel is a transition, not an initializer.
export const badInitial: InitEvent = { action: "cancel" };
// @ts-expect-error The warehouse has no missing field.
export const badField: StepEvent = { action: "reserve", state: { missing: true } };
// @ts-expect-error The free field is an Int, encoded as a JSON number.
export const badCount: StepEvent = { action: "reserve", state: { free: "2" } };
