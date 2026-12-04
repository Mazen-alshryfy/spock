/** A finite, single-question comparison. The port is not a translation of all of Spock. */
export interface FeatureCase {
  id: string;
  feature: 'branching' | 'within' | 'past' | 'words' | 'probability';
  size: number;
  expected: boolean;
  model: string;
  /** Unqualified property/invariant name; an unrelated violation must never count as agreement. */
  property: string;
  spock: string;
  /** Reachable user states on a complete, successful run, not history-product nodes. */
  fullStates?: number;
  other:
    | { tool: 'nusmv'; smv: string }
    | { tool: 'prism'; mdp: string; query: string; choices: number; transitions: number }
    | { tool: 'quint'; quint: string; invariant: string };
}

export type Target = 'jit' | 'vm' | FeatureCase['other']['tool'];
