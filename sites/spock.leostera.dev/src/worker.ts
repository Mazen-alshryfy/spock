/**
 * The spock website at spock.leostera.dev: the page, the playground at /try, /llms.txt for
 * agents, and the mark, logos, install script, styles and spock's wasm build from static
 * assets.
 */
import { resolveBook } from './book/index.ts';
import { landing } from './landing.ts';
import { onboarding } from './onboarding.ts';
import { playground } from './try/page.ts';

const HTML = {
  'content-type': 'text/html; charset=utf-8',
  'cache-control': 'public, max-age=300',
  'content-security-policy':
    "default-src 'none'; style-src 'self'; script-src 'self'; img-src 'self'; font-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'",
  'x-content-type-options': 'nosniff',
  'referrer-policy': 'strict-origin-when-cross-origin',
};

/**
 * The playground's headers: as the other pages', and it may compile WebAssembly (spock) and
 * start a Worker from this origin, which fetches the module from here too.
 */
const TRY = {
  ...HTML,
  'content-security-policy':
    "default-src 'none'; style-src 'self'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; connect-src 'self'; img-src 'self'; font-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'",
};

const TEXT = {
  'content-type': 'text/plain; charset=utf-8',
  'cache-control': 'public, max-age=300',
  'x-content-type-options': 'nosniff',
};

/** The pages; null for what the static assets serve. */
export function handle(request: Request): Response | null {
  const { pathname } = new URL(request.url);
  const pages: Record<string, { body: () => string; headers: Record<string, string> }> = {
    '/': { body: landing, headers: HTML },
    '/llms.txt': { body: () => onboarding, headers: TEXT },
    '/try': { body: playground, headers: TRY },
  };
  if (pathname === '/try/') return Response.redirect(new URL('/try', request.url).toString(), 301);
  const page = pages[pathname];
  if (page) {
    if (request.method !== 'GET' && request.method !== 'HEAD')
      return new Response('Method not allowed', { status: 405, headers: { allow: 'GET, HEAD' } });
    return new Response(request.method === 'HEAD' ? null : page.body(), { headers: page.headers });
  }
  const book = resolveBook(pathname);
  if (!book) return null;
  if (request.method !== 'GET' && request.method !== 'HEAD')
    return new Response('Method not allowed', { status: 405, headers: { allow: 'GET, HEAD' } });
  if (book.redirect) {
    return new Response(null, { status: book.status, headers: { location: book.redirect } });
  }
  return new Response(request.method === 'HEAD' ? null : book.html ?? '', {
    status: book.status,
    headers: HTML,
  });
}

export default {
  async fetch(request, env): Promise<Response> {
    return handle(request) ?? env.ASSETS.fetch(request);
  },
} satisfies ExportedHandler<Env>;
