/**
 * Domain types for *The Little Checker* — an interactive Socratic web book on Spock.
 *
 * Every `.spock` snippet and `.jsonl` trace shown in the book is stored as structured data
 * with executable expectations, so automated tests run every single example through `spock`
 * and verify that quoted verdicts, state counts, and error messages stay 100% truthful.
 */

export interface Choice {
  /** Short label shown on the interactive answer button (supports inline `code` and *em*). */
  readonly label: string;
  /** True for the single canonical answer that unlocks the frame. */
  readonly correct?: boolean;
  /** Gentle *Little Typer*-style explanation shown if the reader picks a wrong option. */
  readonly hint?: string;
}

export interface CodeBlock {
  readonly look: 'editor' | 'terminal';
  readonly title: string;
  readonly text: string;
}

export interface QaFrame {
  readonly kind: 'qa';
  /** Stable slug/id within the chapter (rendered as `#f1`, `#f2`, ...). */
  readonly id: string;
  /** Left-column question paragraphs (supports inline `code`, *em*, **strong**). */
  readonly q: readonly string[];
  /** Optional code or terminal block attached to the question. */
  readonly qCode?: CodeBlock;
  /** Interactive multiple-choice options (2–4 concise choices, exactly one `correct: true`). */
  readonly choices: readonly Choice[];
  /** Right-column canonical answer paragraphs revealed on correct choice or in reading mode. */
  readonly a: readonly string[];
  /** Optional code or terminal block attached to the canonical answer. */
  readonly aCode?: CodeBlock;
}

export interface LawBlock {
  readonly kind: 'law';
  /** Heading such as "The First Law of State". */
  readonly title: string;
  /** One or two crisp sentences stating the law. */
  readonly body: readonly string[];
}

export interface InterludeBlock {
  readonly kind: 'interlude';
  readonly heading: string;
  readonly note: string;
  readonly reserve?: string;
}

export interface ExhibitBlock {
  readonly kind: 'exhibit';
  readonly caption: string;
  readonly files: readonly CodeBlock[];
}

export type Block = QaFrame | LawBlock | InterludeBlock | ExhibitBlock;

export interface VerifiedCheck {
  readonly command: 'check' | 'prove' | 'trace';
  readonly specFile: string;
  readonly model?: string;
  readonly traceFile?: string;
  readonly extraArgs?: readonly string[];
  readonly expectExit: number;
  /** Substrings that must appear in stdout+stderr (verdicts, state counts, key diagnostics). */
  readonly expectContains: readonly string[];
}

export interface VerifiedFile {
  readonly filename: string;
  readonly content: string;
}

export interface Chapter {
  readonly number: number;
  readonly slug: string;
  readonly title: string;
  readonly subtitle: string;
  readonly summary: string;
  readonly epigraph?: { readonly quote: string; readonly by: string };
  readonly blocks: readonly Block[];
  /** Executable `.spock` and `.jsonl` files embedded in this chapter, tested by CI. */
  readonly files: readonly VerifiedFile[];
  /** Commands run against `spock` to verify every claim in this chapter. */
  readonly checks: readonly VerifiedCheck[];
}
