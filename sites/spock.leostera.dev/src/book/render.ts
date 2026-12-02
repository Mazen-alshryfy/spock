/**
 * Minimal e-reader HTML renderer for *The Little Checker* (`/book` and `/book/:slug`).
 *
 * Quiet, bare, content-centered book pages inspired by *The Little Schemer* and
 * *The Little Erlanger*: warm paper, editorial serif prose, two-column Q&A dialogue,
 * framed Laws, and zero UI chrome. Strict-CSP safe (no inline scripts or styles).
 */
import { esc } from '../html.ts';
import { paint } from '../sessions.ts';
import { CHAPTERS } from './chapters/index.ts';
import type { Block, Chapter, Choice, CodeBlock, QaFrame } from './types.ts';

/**
 * Render safe inline prose formatting: `` `code` ``, `**bold**`, and `*italic*`.
 * Stashes backtick spans as placeholders first so `*` inside code stays literal while
 * `**bold around `code`**` still renders cleanly.
 */
export function inline(text: string): string {
  const codes: string[] = [];
  const stashed = text.replace(/`([^`]+)`/g, (_m, inner: string) => {
    const idx = codes.length;
    codes.push(`<code>${esc(inner)}</code>`);
    return `\u0000CODE${idx}\u0000`;
  });
  const formatted = esc(stashed)
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
    .replace(/\*([^*]+)\*/g, '<em>$1</em>');
  return formatted.replace(/\u0000CODE(\d+)\u0000/g, (_m, idx: string) => codes[Number(idx)] ?? '');
}

function paragraphs(lines: readonly string[]): string {
  return lines.map((line) => `<p>${inline(line)}</p>`).join('\n');
}

function codeBlock(block: CodeBlock): string {
  return `<figure class="code-box ${block.look}">
  <pre><code>${paint(block.text, block.look)}</code></pre>
</figure>`;
}

/** Deterministic FNV-1a shuffle so the correct answer is evenly spread across keys 1–4. */
export function orderChoices(choices: readonly Choice[], seedKey: string): readonly Choice[] {
  const out = [...choices];
  let h = 2166136261;
  for (let i = 0; i < seedKey.length; i += 1) {
    h ^= seedKey.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  for (let i = out.length - 1; i > 0; i -= 1) {
    h = (Math.imul(h, 1664525) + 1013904223) >>> 0;
    const j = h % (i + 1);
    const tmp = out[i]!;
    out[i] = out[j]!;
    out[j] = tmp;
  }
  return out;
}

function shell(opts: {
  title: string;
  description: string;
  bodyClass: string;
  body: string;
  chapterSlug?: string;
  prevHref?: string;
  nextHref?: string;
}): string {
  const attrs = [
    `class="${opts.bodyClass}"`,
    opts.chapterSlug ? `data-chapter="${esc(opts.chapterSlug)}"` : '',
    opts.prevHref ? `data-prev-href="${esc(opts.prevHref)}"` : '',
    opts.nextHref ? `data-next-href="${esc(opts.nextHref)}"` : '',
  ]
    .filter(Boolean)
    .join(' ');

  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#fbf8f4" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#141719" media="(prefers-color-scheme: dark)">
<meta name="description" content="${esc(opts.description)}">
<meta property="og:title" content="${esc(opts.title)}">
<meta property="og:description" content="${esc(opts.description)}">
<link rel="icon" type="image/svg+xml" href="/spock.svg">
<link rel="stylesheet" href="/book.css">
<script src="/book.js" defer></script>
<title>${esc(opts.title)}</title>
</head>
<body ${attrs}>
<main class="book">
${opts.body}
</main>
</body>
</html>`;
}

function renderQa(frame: QaFrame, index: number, slug: string): string {
  const ordered = orderChoices(frame.choices, `${slug}:${frame.id}`);
  const buttons = ordered
    .map((choice, i) => {
      const attrs = choice.correct
        ? 'data-correct="true"'
        : `data-hint="${esc(choice.hint ?? 'Not quite — try another one.')}"`;
      return `<button type="button" class="choice" data-key="${i + 1}" ${attrs}>
        <span class="choice-num">${i + 1}.</span>
        <span class="choice-label">${inline(choice.label)}</span>
      </button>`;
    })
    .join('\n');

  const isFirst = index === 0;
  return `<section class="qa frame${isFirst ? ' is-active' : ' is-locked'}" id="${esc(frame.id)}" data-frame-index="${index}" data-frame-id="${esc(frame.id)}" tabindex="-1">
  <div class="q">
    ${paragraphs(frame.q)}
    ${frame.qCode ? codeBlock(frame.qCode) : ''}
  </div>
  <div class="a">
    <div class="quiz" role="group" aria-label="Choose an answer">
      <div class="choices">
        ${buttons}
      </div>
      <p class="hint" role="status" aria-live="polite" hidden></p>
    </div>
    <div class="answer" hidden>
      ${paragraphs(frame.a)}
      ${frame.aCode ? codeBlock(frame.aCode) : ''}
    </div>
  </div>
</section>`;
}

function renderBlock(block: Block, qaIndex: number, slug: string): string {
  if (block.kind === 'qa') return renderQa(block, qaIndex, slug);
  if (block.kind === 'law') {
    return `<section class="law revealable" data-after-qa="${qaIndex - 1}" aria-label="${esc(block.title)}">
  <h2>${esc(block.title)}</h2>
  ${paragraphs(block.body)}
</section>`;
  }
  if (block.kind === 'interlude') {
    return `<section class="interlude revealable" data-after-qa="${qaIndex - 1}">
  <h2>${esc(block.heading)}</h2>
  <p>${inline(block.note)}</p>
  ${block.reserve ? `<div class="reserve"><p>${esc(block.reserve)}</p></div>` : ''}
</section>`;
  }
  return `<section class="exhibit revealable" data-after-qa="${qaIndex - 1}">
  ${block.files.map(codeBlock).join('\n')}
</section>`;
}

export function bookChapter(chapter: Chapter): string {
  const idx = CHAPTERS.findIndex((c) => c.slug === chapter.slug);
  const prev = idx > 0 ? CHAPTERS[idx - 1] : undefined;
  const next = idx >= 0 && idx + 1 < CHAPTERS.length ? CHAPTERS[idx + 1] : undefined;

  let q = 0;
  const renderedBlocks = chapter.blocks
    .map((block) => {
      const html = renderBlock(block, q, chapter.slug);
      if (block.kind === 'qa') q += 1;
      return html;
    })
    .join('\n');

  const prevLink = prev
    ? `<a href="/book/${prev.slug}">← ${prev.number}. ${esc(prev.title)}</a>`
    : `<a href="/book">← Back to the Index</a>`;
  const nextLink = next
    ? `<a href="/book/${next.slug}">${next.number}. ${esc(next.title)} →</a>`
    : `<a href="/book">Back to the Index →</a>`;

  const body = `<header class="running-head">
  <a href="/book">The Little Checker</a>
  <span class="running-ch">${chapter.number}. ${esc(chapter.title)}</span>
</header>

<article class="chapter">
  <h1 class="chapter-title">${chapter.number}. ${esc(chapter.title)}</h1>
  <div class="frames">
    ${renderedBlocks}
  </div>
</article>

<footer class="colophon">
  <nav class="pager" aria-label="Chapter navigation">
    ${prevLink}
    <span class="sep">&mdash;</span>
    ${nextLink}
  </nav>
  <p class="quiet-controls">
    <button type="button" class="text-btn" data-toggle-mode aria-pressed="false">reveal all</button>
    <span class="sep">·</span>
    <button type="button" class="text-btn" data-reset-chapter hidden>start chapter over</button>
    <span class="sep reset-sep" hidden>·</span>
    <a href="/book">contents</a>
  </p>
</footer>`;

  return shell({
    title: `${chapter.number}. ${chapter.title} — The Little Checker`,
    description: chapter.summary,
    bodyClass: 'page-chapter',
    body,
    chapterSlug: chapter.slug,
    prevHref: prev ? `/book/${prev.slug}` : '/book',
    nextHref: next ? `/book/${next.slug}` : undefined,
  });
}

export function bookCover(): string {
  const rows = CHAPTERS.map(
    (ch) => `<li>
      <a href="/book/${ch.slug}"><b>${ch.number}. ${esc(ch.title)}</b></a>
      <span class="toc-comment">// ${esc(ch.subtitle)}</span>
    </li>`,
  ).join('\n');

  const body = `<article class="cover">
  <header class="title-page">
    <h1>The Little Checker</h1>
    <p class="byline">best enjoyed with tea and biscuits</p>
  </header>

  <section class="preface">
    <blockquote>
      <p>Systems have states, and systems take steps. Designing a system requires knowing every state it can reach; a good specification says which steps are allowed and what must never go wrong.</p>
    </blockquote>
    <p>The goal of this little book is to teach you to think in states, actions, invariants, and proofs — starting from zero.</p>
    <p>To talk about concurrent and distributed systems, we must choose a language. We could use a natural language, like Swedish; we could write untyped blackboard mathematics, and speak TLA+; or we could use a typed language with a checker right beside us, like <a href="/">Spock</a>.</p>
    <p>Read slowly. Each question on the left invites an answer on the right. Click a choice — or press <code>1</code> through <code>4</code> — to move forward one frame at a time. (Press <code>r</code> if you’d rather read straight through like paper.)</p>
    <p class="ack">With gratitude to Daniel P. Friedman, Matthias Felleisen, David Thrane Christiansen, and Leslie Lamport.</p>
  </section>

  <section class="contents" aria-labelledby="contents-heading">
    <h2 id="contents-heading">Contents</h2>
    <ol class="toc">
      ${rows}
    </ol>
  </section>

  <footer class="colophon">
    <p><a href="/book/${CHAPTERS[0]!.slug}">Go to Chapter 1 →</a></p>
    <p class="quiet-controls"><a href="/">spock.leostera.dev</a></p>
  </footer>
</article>`;

  return shell({
    title: 'The Little Checker',
    description:
      'A little book about checking every world, one state at a time — in the spirit of The Little Schemer and The Little Typer.',
    bodyClass: 'page-cover',
    body,
    nextHref: `/book/${CHAPTERS[0]!.slug}`,
  });
}

export function bookNotFound(pathname: string): string {
  const body = `<article class="cover">
  <header class="title-page">
    <h1>Unreachable state</h1>
    <p class="byline">No chapter exists at <code>${esc(pathname)}</code>.</p>
  </header>
  <footer class="colophon">
    <p><a href="/book">← Back to the Index</a></p>
  </footer>
</article>`;

  return shell({
    title: 'Not found — The Little Checker',
    description: 'That chapter of The Little Checker does not exist.',
    bodyClass: 'page-cover',
    body,
  });
}
