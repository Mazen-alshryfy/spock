import { describe, expect, test } from 'bun:test';
import { existsSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { join } from 'node:path';
import { CHAPTERS, qaCount } from '../src/book/chapters/index.ts';
import { inline, orderChoices } from '../src/book/render.ts';
import { handle } from '../src/worker.ts';

function resolveSpockBin(): string | null {
  const candidates = [
    process.env.SPOCK_BIN,
    join(homedir(), '.cargo', 'bin', 'spock'),
  ].filter((x): x is string => Boolean(x));
  for (const c of candidates) {
    if (existsSync(c)) return c;
  }
  return null;
}

describe('The Little Checker — structure and routing', () => {
  test('all 8 chapters satisfy Socratic invariants', () => {
    expect(CHAPTERS.length).toBe(8);
    const slugs = new Set<string>();
    const correctPositions = new Set<number>();

    for (const [i, ch] of CHAPTERS.entries()) {
      expect(ch.number).toBe(i + 1);
      expect(slugs.has(ch.slug)).toBe(false);
      slugs.add(ch.slug);
      expect(qaCount(ch)).toBeGreaterThanOrEqual(5);
      expect(ch.blocks.some((b) => b.kind === 'law')).toBe(true);

      const frameIds = new Set<string>();
      for (const b of ch.blocks) {
        if (b.kind !== 'qa') continue;
        expect(frameIds.has(b.id)).toBe(false);
        frameIds.add(b.id);
        expect(b.choices.length).toBeGreaterThanOrEqual(2);
        expect(b.choices.length).toBeLessThanOrEqual(4);
        const correct = b.choices.filter((c) => c.correct);
        expect(correct.length).toBe(1);
        for (const c of b.choices) {
          if (!c.correct) {
            expect((c.hint ?? '').trim().length).toBeGreaterThan(10);
          }
        }
        const ordered = orderChoices(b.choices, `${ch.slug}:${b.id}`);
        correctPositions.add(ordered.findIndex((c) => c.correct));
      }
    }

    // Deterministic shuffle should spread correct answers across keys 1, 2, 3.
    expect(correctPositions.size).toBeGreaterThanOrEqual(3);
  });

  test('inline formatting escapes HTML, keeps `*` literal in code, and allows bold around code', () => {
    expect(inline('Check `a * b < c` and **bold `x`** + *em*')).toBe(
      'Check <code>a * b &lt; c</code> and <strong>bold <code>x</code></strong> + <em>em</em>',
    );
  });

  test('landing page links to /book', async () => {
    const res = handle(new Request('https://spock.leostera.dev/'));
    expect(res?.status).toBe(200);
    const html = await res!.text();
    expect(html).toContain('href="/book"');
    expect(html).toContain('The Little Checker');
  });

  test('GET /book serves the cover, Preface, and all 8 chapters with strict CSP', async () => {
    const res = handle(new Request('https://spock.leostera.dev/book'));
    expect(res).not.toBeNull();
    expect(res!.status).toBe(200);
    expect(res!.headers.get('content-type')).toContain('text/html');
    expect(res!.headers.get('content-security-policy')).toContain("script-src 'self'");
    const html = await res!.text();
    expect(html).toContain('<h1>The Little Checker</h1>');
    expect(html).toContain('Contents');
    for (const ch of CHAPTERS) {
      expect(html).toContain(`/book/${ch.slug}`);
      expect(html).toContain(ch.title);
    }
    // No inline style attributes or inline scripts (strict CSP).
    expect(html).not.toMatch(/\sstyle="/);
    expect(html).not.toMatch(/<script(?![^>]*\bsrc=)/);
  });

  test('GET /book/:slug serves every chapter cleanly and rejects unknown slugs with 404', async () => {
    for (const ch of CHAPTERS) {
      const res = handle(new Request(`https://spock.leostera.dev/book/${ch.slug}`));
      expect(res?.status).toBe(200);
      const html = await res!.text();
      expect(html).toContain(`<h1 class="chapter-title">${ch.number}. ${ch.title}</h1>`);
      expect(html).toContain(`data-chapter="${ch.slug}"`);
      expect(html).toContain('/book.css');
      expect(html).toContain('/book.js');
      expect(html).not.toMatch(/\sstyle="/);
      // No unparsed `**` in rendered prose (ignoring raw markdown inside `data-hint` attributes).
      expect(html.replace(/data-hint="[^"]*"/g, '')).not.toContain('**');
    }

    const slashRedirect = handle(new Request('https://spock.leostera.dev/book/'));
    expect(slashRedirect?.status).toBe(301);
    expect(slashRedirect?.headers.get('location')).toBe('/book');

    const chSlashRedirect = handle(
      new Request(`https://spock.leostera.dev/book/${CHAPTERS[0]!.slug}/`),
    );
    expect(chSlashRedirect?.status).toBe(301);
    expect(chSlashRedirect?.headers.get('location')).toBe(`/book/${CHAPTERS[0]!.slug}`);

    const missing = handle(new Request('https://spock.leostera.dev/book/no-such-chapter'));
    expect(missing?.status).toBe(404);

    const post = handle(new Request('https://spock.leostera.dev/book', { method: 'POST' }));
    expect(post?.status).toBe(405);

    expect(handle(new Request('https://spock.leostera.dev/book.css'))).toBeNull();
    expect(handle(new Request('https://spock.leostera.dev/book.js'))).toBeNull();
  });
});

describe('The Little Checker — executable verification against spock 0.10.0', () => {
  const spockBin = resolveSpockBin();

  for (const ch of CHAPTERS) {
    test(`Chapter ${ch.number} (${ch.slug}): ${ch.checks.length} live spock checks`, () => {
      expect(ch.checks.length).toBeGreaterThan(0);
      if (!spockBin) {
        throw new Error('spock binary not found (set SPOCK_BIN or install ~/.cargo/bin/spock)');
      }

      const dir = mkdtempSync(join(tmpdir(), `little-checker-ch${ch.number}-`));
      try {
        for (const f of ch.files) {
          writeFileSync(join(dir, f.filename), f.content, 'utf8');
        }

        for (const chk of ch.checks) {
          const args: string[] = [chk.command, chk.specFile];
          if (chk.command === 'trace') {
            if (!chk.traceFile) throw new Error(`Missing traceFile for ${chk.specFile}`);
            args.push(chk.traceFile);
          }
          if (chk.model) {
            args.push('--model', chk.model);
          }
          if (chk.command === 'check' || chk.command === 'prove') {
            args.push('--no-cache');
          }
          if (chk.extraArgs) {
            args.push(...chk.extraArgs);
          }

          const proc = Bun.spawnSync([spockBin, ...args], {
            cwd: dir,
            stdout: 'pipe',
            stderr: 'pipe',
          });
          const combined = `${proc.stdout.toString()}\n${proc.stderr.toString()}`;
          if (proc.exitCode !== chk.expectExit) {
            throw new Error(
              `Chapter ${ch.number} failed: spock ${args.join(' ')}\n` +
                `Expected exit ${chk.expectExit}, got ${proc.exitCode}\nOutput:\n${combined}`,
            );
          }
          for (const needle of chk.expectContains) {
            expect(combined).toContain(needle);
          }
        }
      } finally {
        rmSync(dir, { recursive: true, force: true });
      }
    });
  }
});
