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
spock_trace = "0.3"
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

A trace that no behavior matches fails the test with what `spock trace` prints for it:

```text
error: no behavior of two matches line 3 of the trace
 --> the trace:3:1
  |
3 | {"action":"incr","args":["b"],"state":{"x":1}}
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
the spec's State::incr(b) gives x = 2, and the line says x = 1
a behavior that matches lines 1 to 2, 2 states:
  1  State::init  // line 1
       x = 0
       done = {}
  2  State::incr(a)  // line 2
       x = 1
       done = {a}
two: a behavior matches 2 of 3 states of the trace (at most 1 candidate state, 4 generated in 0.00 s)
```

`Trace::to_file` also writes the lines to a file, which `spock trace` checks from the command
line. Checking brings in spock's compiler and engine. To record without them, depend on
`spock_trace` with `default-features = false`, and enable `check` in your tests.
