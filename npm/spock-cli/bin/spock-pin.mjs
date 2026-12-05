#!/usr/bin/env node
import { pinActions } from "../pin-actions.mjs";

const usage = `Usage: spock-pin SPEC --model MODEL (--invariant NAME | --step-property NAME) --out FILE
                 [--max-distinct N] [--timeout-ms N]

Save a new JSON array of action names and arguments. Choose the exact invariant
or step property whose violation reaches the desired state or transition.
Replay the inputs against fresh application state; do not use them as observations.`;

function options(argv) {
  const [spec, ...flags] = argv;
  const known = new Set(["--model", "--invariant", "--step-property", "--out", "--max-distinct", "--timeout-ms"]);
  if (!spec || spec.startsWith("-")) throw new Error("expected a spec path as the first argument");
  const values = new Map();
  for (let i = 0; i < flags.length; i += 2) {
    const flag = flags[i], value = flags[i + 1];
    if (!known.has(flag)) throw new Error(`unknown option: ${flag}`);
    if (values.has(flag)) throw new Error(`repeated option: ${flag}`);
    if (!value || value.startsWith("--")) throw new Error(`missing value for ${flag}`);
    values.set(flag, value);
  }
  const integer = flag => {
    if (!values.has(flag)) return undefined;
    const value = values.get(flag);
    if (!/^[0-9]+$/.test(value)) throw new Error(`expected a positive integer for ${flag}`);
    return Number(value);
  };
  return [values.get("--out"), { spec, model: values.get("--model"), invariant: values.get("--invariant"),
    stepProperty: values.get("--step-property"), maxDistinct: integer("--max-distinct"), timeoutMs: integer("--timeout-ms") }];
}

const argv = process.argv.slice(2);
if (argv.length === 1 && ["-h", "--help"].includes(argv[0])) {
  console.log(usage);
} else {
  try {
    const [output, search] = options(argv);
    pinActions(output, search);
    console.log(`Saved action inputs to ${output}`);
  } catch (error) {
    console.error(`spock-pin: ${error.message}\nRun spock-pin --help for usage.`);
    process.exitCode = 1;
  }
}
