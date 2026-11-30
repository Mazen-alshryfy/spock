# spock_trace

Check that your code does what its [spock](https://github.com/leostera/spock) spec says.
Your code records each step it takes as a line of a trace, and a test checks the trace
against the spec. The test passes if some behavior of the spec matches every line. It fails
at the first line no behavior explains, and says why.

- **Finds real bugs:** a lost update, a step taken twice, a message handled out of order.
- **Logs only what you see:** a line may leave out any part of the state, and the spec fills
  in the rest with every value it allows.
- **Steps you can't log:** list them in the model, `hidden = [State::lose];`, and any number
  of them may come between two lines.

## Getting started

```toml
[dependencies]
spock_trace = "0.1"
serde_json = "1"
```

Record a step while the code still holds what makes it atomic, such as its lock:

```rust
use serde_json::json;

let trace = spock_trace::Trace::new();
trace.init(json!({ "x": 0, "done": [] }));

let mut x = counter.lock().unwrap();
*x += 1;
trace.step("incr", "a", json!({ "x": *x }));
```

Then check it in a test:

```rust
spock_trace::check("specs/counter.spock", Some("two"), &trace).unwrap();
```

A trace that no behavior matches fails the test with the reason:

```text
no behavior of two matches line 3 of the trace:
  {"action":"incr","args":["b"],"state":{"x":1}}
from State { x: 1, done: {a} }, State::incr(b) gives x = 2, and the line says 1
a behavior that matches lines 1 to 2:
    line 1  State { x: 0, done: {} }
    line 2  State::incr(a) -> State { x: 1, done: {a} }
```

`Trace::to_file` also writes the lines to a file, which `spock trace` checks from the command
line. Checking brings in spock's compiler and engine. To record without them, depend on
`spock_trace` with `default-features = false`, and enable `check` in your tests.
