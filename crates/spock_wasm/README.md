# spock_wasm

[spock](https://github.com/leostera/spock) in wasm, for Cloudflare Workers, Durable
Objects and browsers (RFD0011). It checks a spec, or a trace of a system's run against a
spec, from JavaScript, and returns the report `spock check --json` or `spock trace --json`
prints, by the same code.

```js
import { initSync, check } from "./pkg/spock_wasm.js";
import wasm from "./pkg/spock_wasm_bg.wasm";

initSync({ module: wasm });
const report = JSON.parse(check(source, JSON.stringify({ model: "small", maxDistinct: 200_000 })));
```

- **`check(source, options)`:** checks a model of `source`, a `.spock` file's text. `options`
  is a JSON object: `path`, the spec's path in the report (`spec.spock` unless given), `model`,
  which a spec with one model needn't name, and `maxDistinct`. It throws if `options` is
  something else.
- **`trace(source, trace, options)`:** checks `trace`, JSON lines as `spock trace` reads
  them, against a model of `source` (RFD0008). `options`: `path`, `tracePath` (`trace.jsonl`
  unless given), `model` and `maxStates`.

A Worker can't make code at run time, so the engine runs the compiled code with the VM's loop,
on one thread. On five of RFD0004's models, one run each in node, a check takes 1.4 to 1.7
times as long as natively on the loop, and 2.7 to 4.0 times as long as on machine code:
3.3 s for MCLamportMutex's 724,274 states. A Worker has 128 MB of memory, and a check takes
150 to 800 bytes a state, so checks of more than a few hundred thousand states need a smaller
model or `maxDistinct`.

A spec that uses another can't be checked yet: there is no file system to read it from.

## Building

`./build.sh` builds the module and its bindings into `pkg/`. It needs the
`wasm32-unknown-unknown` target and the wasm-bindgen CLI at the version in `Cargo.lock`.
