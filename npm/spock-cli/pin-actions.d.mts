type Goal = { invariant: string; stepProperty?: never } | { stepProperty: string; invariant?: never };

/** Save ordered { action, args } inputs from exactly this state or transition counterexample.
 * Creates a new file; refuses existing cases, incomplete checks and inexact JS arguments.
 * Replay on a fresh application; feed its observations to spock trace.
 */
export declare function pinActions(output: string, search: Goal & {
  spec: string;
  model: string;
  maxDistinct?: number;
  timeoutMs?: number;
}): void;
