import { describe, expect, test } from 'bun:test';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { handle } from '../src/worker.ts';

describe('spock.leostera.dev worker', () => {
  test('serves landing page HTML with strict CSP', async () => {
    const res = handle(new Request('https://spock.leostera.dev/'));
    expect(res).not.toBeNull();
    expect(res!.status).toBe(200);
    expect(res!.headers.get('content-type')).toContain('text/html');
    expect(res!.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="title">spock</h1>');
    expect(html).toContain('src="/spock.svg"');
    expect(html).toContain('176/176');
    expect(html).toContain('179/179');
    expect(html).toContain('href="/book"');
    expect(html).toContain('spock.leostera.dev/llms.txt');
    expect(html).toContain('/paper.pdf');
    expect(html).toContain('/typed-tla.pdf');
  });

  test('serves /llms.txt as plain text', async () => {
    const res = handle(new Request('https://spock.leostera.dev/llms.txt'));
    expect(res).not.toBeNull();
    expect(res!.status).toBe(200);
    expect(res!.headers.get('content-type')).toContain('text/plain');
    const txt = await res!.text();
    expect(txt).toContain('spock skill');
    expect(txt).toContain('spock_trace');
    expect(txt).toContain('vitest-spock');
    // Agents install or upgrade to the latest release, never keep whatever is installed.
    expect(txt).toContain('releases/latest');
    expect(txt).toContain('install.sh | sh');
    expect(txt).toContain('spock-cli@latest');
    expect(txt).not.toMatch(/\(v0\.\d+\)/);
  });

  test('rejects POST with 405 and delegates static assets to ASSETS', () => {
    const post = handle(new Request('https://spock.leostera.dev/', { method: 'POST' }));
    expect(post?.status).toBe(405);
    expect(handle(new Request('https://spock.leostera.dev/site.css'))).toBeNull();
    expect(handle(new Request('https://spock.leostera.dev/install.sh'))).toBeNull();
  });

  test('install.sh checks SHA256SUMS.txt and targets leostera/spock', () => {
    const script = readFileSync(resolve(import.meta.dir, '../public/install.sh'), 'utf8');
    expect(script).toContain('leostera/spock');
    expect(script).toContain('SHA256SUMS.txt');
    expect(script).toContain('x86_64-unknown-linux-musl');
    expect(script).toContain('aarch64-apple-darwin');
  });
});
