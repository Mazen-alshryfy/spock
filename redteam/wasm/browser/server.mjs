// The browser harness's static server: application/wasm (streaming compilation), COOP/COEP (a
// cross-origin isolated page), no caching, and /pkg/ served from build.sh's package.
// usage: node server.mjs PKG_DIR PORT   (wasm_browser.mjs starts it itself)
import { createServer } from "node:http";
import { readFile, stat } from "node:fs/promises";
import { extname, join, normalize, dirname } from "node:path";
import { fileURLToPath } from "node:url";
const www = join(dirname(fileURLToPath(import.meta.url)), "www");
const [pkg, port] = [process.argv[2], Number(process.argv[3] || 8765)];
const MIME = { ".html": "text/html", ".js": "text/javascript", ".mjs": "text/javascript", ".wasm": "application/wasm",
  ".json": "application/json", ".css": "text/css" };
createServer(async (req, res) => {
  const path = decodeURIComponent(new URL(req.url, "http://x").pathname);
  const [root, rel] = path.startsWith("/pkg/") ? [pkg, path.slice(5)] : [www, path.slice(1) || "index.html"];
  const p = normalize(join(root, rel));
  if (!p.startsWith(normalize(root))) { res.writeHead(403); return res.end(); }
  try {
    if (!(await stat(p)).isFile()) throw new Error("not a file");
    res.writeHead(200, { "content-type": MIME[extname(p)] || "application/octet-stream",
      "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp",
      "cache-control": "no-store" });
    res.end(await readFile(p));
  } catch { res.writeHead(404); res.end("not found"); }
}).listen(port, "127.0.0.1", () => console.log(`listening ${port}`));
