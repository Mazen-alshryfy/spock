// The playground's checker: spock's wasm build, in a module Worker so a long check never
// blocks the page and Cancel can end it by terminating the Worker. The page compiles the
// module once and sends it with `init`; a Worker that gets none fetches it itself.
//
//   page → worker  { type: 'init', module: WebAssembly.Module | null }
//   worker → page  { type: 'ready' } or { type: 'failed', message }
//   page → worker  { type: 'check', id, source, options }
//   worker → page  { type: 'report', id, report, ms } or { type: 'error', id, name, message, ms }
import init, { check, initSync } from './pkg/spock.js';

/** Whether spock takes the playground's `text` option: unknown until a check says. */
let text = true;

self.onmessage = async ({ data }) => {
  if (data.type === 'init') {
    try {
      if (data.module) initSync({ module: data.module });
      else await init({ module_or_path: new URL('./pkg/spock_wasm_bg.wasm', import.meta.url) });
      self.postMessage({ type: 'ready' });
    } catch (error) {
      self.postMessage({ type: 'failed', message: String(error?.message ?? error) });
    }
    return;
  }
  if (data.type !== 'check') return;
  const started = performance.now();
  try {
    const report = run(data.source, data.options);
    self.postMessage({ type: 'report', id: data.id, report, ms: performance.now() - started });
  } catch (error) {
    self.postMessage({
      type: 'error',
      id: data.id,
      name: String(error?.name ?? 'Error'),
      message: String(error?.message ?? error),
      ms: performance.now() - started,
    });
  }
};

/** The report, with what `spock check` prints as `text` where this build of spock can say it. */
function run(source, options) {
  if (text) {
    try {
      return check(source, { ...options, text: true });
    } catch (error) {
      // A build without the option refuses it as an unknown field, and keeps its instance.
      if (error?.name !== 'SpockError' || !/unknown field `text`/.test(error.message)) throw error;
      text = false;
    }
  }
  return check(source, options);
}
