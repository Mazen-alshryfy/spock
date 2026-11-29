# specs

Specs written in spock. Most are ports of TLA+ specs in
[tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT), each with the models of the TLC
config it was ported from.

`pairs.json` lists the ports for the oracle (RFD0003): each entry is a spec and model here, and
the TLA+ spec and config it was ported from, relative to a checkout of tlaplus/Examples.
`unported` names the properties of the config the port doesn't check yet, such as
refinements.

Every spec here parses and every model lowers on each `cargo gc test`.
