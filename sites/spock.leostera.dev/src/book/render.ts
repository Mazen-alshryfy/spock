/**
 * HTML renderer for *The Little Checker* (`/book` and `/book/:slug`).
 *
 * Pure server-side HTML with zero inline scripts/styles (preserving the site's strict CSP).
 * Interactive progression, keyboard shortcuts, and localStorage persistence live in `/book.js`.
 */
import { esc } from '../html.ts';
import { paint } from '../sessions.ts';
import { CHAPTERS, qaCount } from './chapters/index.ts';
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
  <figcaption class="code-head"><span>${esc(block.title)}</span></figcaption>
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

function renderSidebar(activeSlug: string | null): string {
  const items = CHAPTERS.map((ch) => {
    const active = ch.slug === activeSlug;
    const count = qaCount(ch);
    return `<li>
      <a class="toc-link${active ? ' is-active' : ''}" href="/book/${ch.slug}"${active ? ' aria-current="page"' : ''} data-toc-slug="${ch.slug}" data-toc-total="${count}">
        <span class="toc-num">${ch.number}</span>
        <span class="toc-text">
          <b>${esc(ch.title)}</b>
          <small>${esc(ch.subtitle)}</small>
        </span>
        <span class="toc-stat" aria-label="${count} frames">0/${count}</span>
      </a>
    </li>`;
  }).join('\n');

  return `<aside class="rail" id="book-rail" aria-label="Book contents">
  <div class="rail-head">
    <a class="brand" href="/book">
      <img src="/spock.svg" width="28" height="28" alt="">
      <span><b>The Little Checker</b><small>a spock v0.10 book</small></span>
    </a>
    <button type="button" class="rail-close" data-close-drawer aria-label="Close contents">×</button>
  </div>
  <nav class="rail-nav">
    <a class="toc-preface${activeSlug === null ? ' is-active' : ''}" href="/book"${activeSlug === null ? ' aria-current="page"' : ''}>
      <span class="toc-num">0</span>
      <span><b>Preface &amp; Index</b></span>
    </a>
    <ol class="toc-list">
      ${items}
    </ol>
  </nav>
  <div class="rail-foot">
    <button type="button" class="mode-btn" data-toggle-mode aria-pressed="false">
      <span>Reading mode</span><kbd>R</kbd>
    </button>
    <div class="rail-links">
      <a href="/">← spock.leostera.dev</a>
      <button type="button" class="kbd-btn" data-toggle-keys aria-expanded="false" title="Keyboard shortcuts">Keys <kbd>?</kbd></button>
    </div>
  </div>
</aside>
<div class="rail-backdrop" data-close-drawer hidden></div>`;
}

function renderKeysModal(): string {
  return `<div class="keys-dialog" id="keys-dialog" role="dialog" aria-modal="true" aria-labelledby="keys-title" hidden>
  <div class="keys-card">
    <div class="keys-head">
      <h2 id="keys-title">Keyboard shortcuts</h2>
      <button type="button" class="rail-close" data-close-keys aria-label="Close">×</button>
    </div>
    <dl class="keys-list">
      <div><dt><kbd>1</kbd>–<kbd>4</kbd></dt><dd>Pick an answer on the active frame</dd></div>
      <div><dt><kbd>j</kbd> / <kbd>↓</kbd></dt><dd>Move to the next unlocked frame</dd></div>
      <div><dt><kbd>k</kbd> / <kbd>↑</kbd></dt><dd>Move to the previous frame</dd></div>
      <div><dt><kbd>r</kbd></dt><dd>Toggle Reading mode (reveal all answers)</dd></div>
      <div><dt><kbd>[</kbd> / <kbd>]</kbd></dt><dd>Previous / next chapter</dd></div>
      <div><dt><kbd>?</kbd> / <kbd>Esc</kbd></dt><dd>Show or hide this reference</dd></div>
    </dl>
  </div>
</div>`;
}

function shell(opts: {
  title: string;
  description: string;
  activeSlug: string | null;
  topBar: string;
  body: string;
  chapterSlug?: string;
  totalQa?: number;
  prevHref?: string;
  nextHref?: string;
}): string {
  const attrs = [
    opts.chapterSlug ? `data-chapter="${esc(opts.chapterSlug)}"` : 'data-book-cover="true"',
    opts.totalQa !== undefined ? `data-total-qa="${opts.totalQa}"` : '',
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
<meta name="theme-color" content="#111517" media="(prefers-color-scheme: dark)">
<meta name="description" content="${esc(opts.description)}">
<meta property="og:title" content="${esc(opts.title)}">
<meta property="og:description" content="${esc(opts.description)}">
<link rel="icon" type="image/svg+xml" href="/spock.svg">
<link rel="stylesheet" href="/book.css">
<script src="/book.js" defer></script>
<title>${esc(opts.title)}</title>
</head>
<body ${attrs}>
<div class="shell">
  ${renderSidebar(opts.activeSlug)}
  <div class="stage">
    ${opts.topBar}
    <main class="content" id="main">
      ${opts.body}
    </main>
  </div>
</div>
${renderKeysModal()}
</body>
</html>`;
}

function renderQa(frame: QaFrame, index: number, slug: string): string {
  const ordered = orderChoices(frame.choices, `${slug}:${frame.id}`);
  const buttons = ordered
    .map((choice, i) => {
      const attrs = choice.correct
        ? 'data-correct="true"'
        : `data-hint="${esc(choice.hint ?? 'Not quite — try another one!')}"`;
      return `<button type="button" class="choice" data-key="${i + 1}" ${attrs}>
        <kbd class="choice-key">${i + 1}</kbd>
        <span class="choice-label">${inline(choice.label)}</span>
      </button>`;
    })
    .join('\n');

  const isFirst = index === 0;
  return `<section class="qa frame${isFirst ? ' is-active' : ' is-locked'}" id="${esc(frame.id)}" data-frame-index="${index}" data-frame-id="${esc(frame.id)}" tabindex="-1">
  <div class="q">
    <div class="frame-meta"><a class="frame-num" href="#${esc(frame.id)}" aria-label="Frame ${index + 1}">${index + 1}</a></div>
    <div class="prose">
      ${paragraphs(frame.q)}
      ${frame.qCode ? codeBlock(frame.qCode) : ''}
    </div>
  </div>
  <div class="a">
    <div class="quiz" role="group" aria-label="Choose the best answer for frame ${index + 1}">
      <div class="choices">
        ${buttons}
      </div>
      <p class="hint" role="status" aria-live="polite" hidden></p>
    </div>
    <div class="answer" hidden>
      <div class="answer-badge" aria-hidden="true">✓</div>
      <div class="prose">
        ${paragraphs(frame.a)}
        ${frame.aCode ? codeBlock(frame.aCode) : ''}
      </div>
    </div>
  </div>
</section>`;
}

function renderBlock(block: Block, qaIndex: number, slug: string): string {
  if (block.kind === 'qa') return renderQa(block, qaIndex, slug);
  if (block.kind === 'law') {
    return `<aside class="law revealable" data-after-qa="${qaIndex - 1}" aria-label="${esc(block.title)}">
  <p class="law-kicker">Law</p>
  <h2>${esc(block.title)}</h2>
  <div class="prose">${paragraphs(block.body)}</div>
</aside>`;
  }
  if (block.kind === 'interlude') {
    return `<aside class="interlude revealable" data-after-qa="${qaIndex - 1}">
  <h2>${esc(block.heading)}</h2>
  <p>${inline(block.note)}</p>
  ${block.reserve ? `<div class="reserve"><span>${esc(block.reserve)}</span></div>` : ''}
</aside>`;
  }
  return `<section class="exhibit revealable" data-after-qa="${qaIndex - 1}">
  <p class="exhibit-caption">${inline(block.caption)}</p>
  <div class="exhibit-grid">${block.files.map(codeBlock).join('\n')}</div>
</section>`;
}

export function bookChapter(chapter: Chapter): string {
  const idx = CHAPTERS.findIndex((c) => c.slug === chapter.slug);
  const prev = idx > 0 ? CHAPTERS[idx - 1] : undefined;
  const next = idx >= 0 && idx + 1 < CHAPTERS.length ? CHAPTERS[idx + 1] : undefined;
  const total = qaCount(chapter);

  let q = 0;
  const renderedBlocks = chapter.blocks
    .map((block) => {
      const html = renderBlock(block, q, chapter.slug);
      if (block.kind === 'qa') q += 1;
      return html;
    })
    .join('\n');

  const topBar = `<header class="topbar">
  <div class="topbar-left">
    <button type="button" class="menu-btn" data-open-drawer aria-label="Open chapters" aria-controls="book-rail">☰</button>
    <span class="crumb"><a href="/book">The Little Checker</a> <span class="sep">/</span> <b>Ch. ${chapter.number}</b></span>
  </div>
  <div class="topbar-right">
    <span class="prog-text" data-prog-text>0 / ${total}</span>
    <button type="button" class="topbar-mode" data-toggle-mode aria-pressed="false" title="Toggle reading mode (R)">Read all</button>
    <button type="button" class="topbar-reset" data-reset-chapter title="Reset this chapter's progress" hidden>Reset</button>
  </div>
  <div class="prog-track" aria-hidden="true"><div class="prog-fill" data-prog-fill></div></div>
</header>`;

  const prevLink = prev
    ? `<a class="pager-link prev" href="/book/${prev.slug}"><span>← Chapter ${prev.number}</span><b>${esc(prev.title)}</b></a>`
    : `<a class="pager-link prev" href="/book"><span>← Preface</span><b>Table of Contents</b></a>`;
  const nextLink = next
    ? `<a class="pager-link next" href="/book/${next.slug}"><span>Chapter ${next.number} →</span><b>${esc(next.title)}</b></a>`
    : `<a class="pager-link next" href="/book"><span>Finish →</span><b>Back to Index</b></a>`;

  const body = `<article class="chapter">
  <header class="chapter-head">
    <p class="chapter-num">Chapter ${chapter.number}</p>
    <h1>${esc(chapter.title)}</h1>
    <p class="chapter-sub">${esc(chapter.subtitle)}</p>
    ${chapter.epigraph ? `<blockquote class="epigraph"><p>“${esc(chapter.epigraph.quote)}”</p><footer>— ${esc(chapter.epigraph.by)}</footer></blockquote>` : ''}
    <p class="chapter-tip">Press <kbd>1</kbd>–<kbd>4</kbd> or click an answer to advance · <kbd>R</kbd> to read straight through · every snippet verified on <code>spock 0.10.0</code></p>
  </header>
  <div class="frames">
    ${renderedBlocks}
  </div>
  <nav class="pager" aria-label="Chapter navigation">
    ${prevLink}
    ${nextLink}
  </nav>
</article>`;

  return shell({
    title: `${chapter.number}. ${chapter.title} — The Little Checker`,
    description: chapter.summary,
    activeSlug: chapter.slug,
    topBar,
    body,
    chapterSlug: chapter.slug,
    totalQa: total,
    prevHref: prev ? `/book/${prev.slug}` : '/book',
    nextHref: next ? `/book/${next.slug}` : undefined,
  });
}

export function bookCover(): string {
  const totalFrames = CHAPTERS.reduce((acc, ch) => acc + qaCount(ch), 0);
  const totalChecks = CHAPTERS.reduce((acc, ch) => acc + ch.checks.length, 0);

  const topBar = `<header class="topbar">
  <div class="topbar-left">
    <button type="button" class="menu-btn" data-open-drawer aria-label="Open chapters" aria-controls="book-rail">☰</button>
    <span class="crumb"><b>The Little Checker</b> <span class="sep">·</span> <span>spock v0.10.0</span></span>
  </div>
  <div class="topbar-right">
    <a class="topbar-home" href="/">← spock</a>
    <button type="button" class="topbar-mode" data-toggle-mode aria-pressed="false" title="Toggle reading mode (R)">Read all</button>
  </div>
</header>`;

  const chapterRows = CHAPTERS.map((ch) => {
    const count = qaCount(ch);
    return `<li>
      <a class="index-row" href="/book/${ch.slug}" data-index-slug="${ch.slug}" data-index-total="${count}">
        <span class="index-num">${ch.number}</span>
        <span class="index-body">
          <b>${esc(ch.title)}</b>
          <span class="index-sub">${esc(ch.subtitle)}</span>
          <span class="index-desc">${esc(ch.summary)}</span>
        </span>
        <span class="index-meta">
          <span class="index-prog" data-index-prog>0 / ${count}</span>
          <span class="index-arrow" aria-hidden="true">→</span>
        </span>
      </a>
    </li>`;
  }).join('\n');

  const body = `<article class="cover">
  <header class="cover-hero">
    <p class="cover-kicker">An interactive Socratic book · best enjoyed with tea &amp; biscuits</p>
    <h1>The Little Checker</h1>
    <p class="cover-lead">From a single desk lamp to proving Two-Phase Commit for all <em>N</em> and validating real production traces — one tiny question at a time.</p>
    <div class="cover-cta">
      <a class="cta-primary" href="/book/${CHAPTERS[0]!.slug}" data-continue-cta>Start Chapter 1 →</a>
      <span class="cta-stats">${CHAPTERS.length} chapters · ${totalFrames} interactive frames · ${totalChecks} live-verified <code>spock</code> checks</span>
    </div>
  </header>

  <section class="preface" aria-labelledby="preface-heading">
    <h2 id="preface-heading">Preface</h2>
    <blockquote class="epigraph preface-quote">
      <p>Systems have states, and systems take steps. Designing a system requires knowing every state it can reach; a good specification says which steps are allowed and what must never go wrong.</p>
    </blockquote>
    <div class="prose">
      <p>The goal of this little book is to teach you to think in <strong>states, actions, invariants, and proofs</strong> — starting from zero knowledge.</p>
      <p>To talk about concurrent and distributed systems, we have to choose a language. We could use a natural language, like English or Swedish; we could write untyped blackboard math in TLA+; or we could use a statically typed language with a fast native checker and automatic prover right beside us — like <a href="/">Spock</a>.</p>
      <p><strong>How to read this book:</strong> read slowly. Every frame asks one small question on the left and offers a handful of answers on the right. Press <kbd>1</kbd>–<kbd>4</kbd> (or click) to pick your answer. If you miss one, the book gently explains why and lets you try again right away. Prefer reading straight through like a paper book? Press <kbd>R</kbd> anytime for <em>Reading mode</em>.</p>
      <p class="ack">In warm tribute to Daniel P. Friedman, Matthias Felleisen, David Thrane Christiansen (<em>The Little Schemer</em> &amp; <em>The Little Typer</em>), and Leslie Lamport.</p>
    </div>
  </section>

  <section class="index" aria-labelledby="contents-heading">
    <div class="index-head">
      <h2 id="contents-heading">Contents</h2>
      <span class="index-overall" data-overall-prog>0 / ${totalFrames} frames answered</span>
    </div>
    <ol class="index-list">
      ${chapterRows}
    </ol>
  </section>

  <footer class="book-footer">
    <p>Every <code>.spock</code> snippet, trace, verdict, and state count in this book is executed and verified automatically against <code>spock 0.10.0</code>.</p>
    <p><a href="/">spock.leostera.dev</a> · <a href="/typed-tla.pdf">Typed TLA paper</a> · <a href="/paper.pdf">Systems paper</a> · <a href="https://github.com/leostera/spock">GitHub</a></p>
  </footer>
</article>`;

  return shell({
    title: 'The Little Checker — an interactive book on Spock',
    description:
      'Learn model checking, invariants, fairness, inductive proofs, Two-Phase Commit, and trace validation in Spock through interactive Socratic Q&A frames.',
    activeSlug: null,
    topBar,
    body,
    nextHref: `/book/${CHAPTERS[0]!.slug}`,
  });
}

export function bookNotFound(pathname: string): string {
  const topBar = `<header class="topbar">
  <div class="topbar-left">
    <button type="button" class="menu-btn" data-open-drawer aria-label="Open chapters" aria-controls="book-rail">☰</button>
    <span class="crumb"><a href="/book">The Little Checker</a> <span class="sep">/</span> <b>404</b></span>
  </div>
  <div class="topbar-right">
    <a class="topbar-home" href="/book">Contents</a>
  </div>
</header>`;

  const body = `<article class="cover">
  <header class="cover-hero">
    <p class="cover-kicker">Unreachable state</p>
    <h1>Page not found</h1>
    <p class="cover-lead">No chapter exists at <code>${esc(pathname)}</code>. Perhaps that branch was pruned by a <code>require</code> guard.</p>
    <div class="cover-cta">
      <a class="cta-primary" href="/book">Back to The Little Checker →</a>
    </div>
  </header>
</article>`;

  return shell({
    title: 'Not found — The Little Checker',
    description: 'That chapter of The Little Checker does not exist.',
    activeSlug: null,
    topBar,
    body,
  });
}
