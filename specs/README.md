# specs

Specs written in spock. Most are ports of TLA+ specs in
[tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT), each with the models of the TLC
config it was ported from.

`pairs.json` lists the ports for the oracle (RFD0003): each entry is a spec and model here, and
the TLA+ spec and config it was ported from, relative to a checkout of tlaplus/Examples.
`unported` names the properties of the config the port doesn't check yet, such as
refinements. `"symmetry": false` marks a port that leaves out the config's `SYMMETRY`, which
the engine doesn't apply yet; the oracle then runs TLC without it too.
`"action_composition": true` turns on TLC's experimental `\cdot`, which the config's spec
uses, as tlaplus/Examples' CI does.

Every spec here parses and every model lowers on each `cargo gc test`, and the engine's tests
check each pair's answer. The oracle compares them with TLC itself:

```console
$ cargo gc build --release -p spock -p spock_oracle
$ target/release/spock_oracle --examples <tlaplus/Examples> \
    --class-path <tlapm>/library --class-path <CommunityModules>/modules
```
