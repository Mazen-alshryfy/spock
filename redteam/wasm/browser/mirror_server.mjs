// The deployed /try, served locally from a mirror directory (mirror.sh) with another pkg/, under the
// site's headers (its CSP, nosniff), so try_sweep.mjs can run the real page against any build.
// usage: node mirror_server.mjs DIR [PORT=8772]
import { createServer } from "node:http";
import { readFile } from "node:fs/promises";
import { join, extname, normalize } from "node:path";
const [dir, port] = [process.argv[2], Number(process.argv[3] || 8772)];
const types = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".css": "text/css", ".svg": "image/svg+xml", ".woff2": "font/woff2", ".json": "application/json", ".wasm": "application/wasm" };
const csp = "default-src 'none'; style-src 'self'; img-src 'self'; font-src 'self'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'";
createServer(async (req, res) => {
  let p = decodeURIComponent(new URL(req.url, "http://x").pathname);
  if (p === "/try" || p === "/try/") p = "/try/index.html";
  const f = join(dir, normalize(p).replace(/^(\.\.[/\\])+/, ""));
  try {
    const body = await readFile(f);
    res.writeHead(200, { "content-type": types[extname(f)] || "application/octet-stream", "cache-control": "no-store", "content-security-policy": csp, "x-content-type-options": "nosniff" });
    res.end(body);
  } catch { res.writeHead(404); res.end("not found"); }
}).listen(port, "127.0.0.1", () => console.log(`mirror on http://127.0.0.1:${port}/try`));
