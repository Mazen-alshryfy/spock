// One spock_wasm instance in a module Worker, driven by messages: {id, op, source, options, trace}.
import init, { check, trace } from "./pkg/spock.js";
const ready = init();
self.onmessage = async (ev) => {
  const { id, op, source, options = {} } = ev.data;
  try { await ready; } catch (e) { return self.postMessage({ id, ok: false, error: { name: "InitError", message: String(e) } }); }
  const t0 = performance.now();
  try {
    const r = op === "trace" ? trace(source, ev.data.trace, options) : check(source, options);
    self.postMessage({ id, ok: true, result: r, ms: performance.now() - t0 });
  } catch (e) {
    self.postMessage({ id, ok: false, error: { name: e?.constructor?.name ?? typeof e, message: String(e?.message ?? e).slice(0, 2000) }, ms: performance.now() - t0 });
  }
};
