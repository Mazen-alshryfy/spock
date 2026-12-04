// The playground: an editor for a spec, and the report spock gives it, from spock's wasm build
// in a Worker (worker.js). The page compiles the module once, as it loads, and gives it to each
// Worker it starts; Cancel terminates the Worker and starts another, which only instantiates.
// A link carries a spec in its hash, compressed (link.js); the editor keeps a draft in
// localStorage.
import { pack, unpack } from './link.js';

const $ = (id) => document.getElementById(id);
const source = $('source');
const paint = document.querySelector('.paint code');
const paintPre = document.querySelector('.paint');
const gutter = document.querySelector('.gutter');
const output = $('output');
const status = $('status');
const said = $('say');
const clock = $('clock');
const runButton = $('run');
const cancelButton = $('cancel');
const shareButton = $('share');
const exampleSelect = $('example');
const modelSelect = $('model');
const limitSelect = $('limit');
const fileName = $('file');
const blurb = $('blurb');

const EXAMPLES = JSON.parse($('examples').textContent);
const WASM = '/try/pkg/spock_wasm_bg.wasm';
const DRAFT = 'spock-try-draft';
const MAC = /Mac|iPhone|iPad/.test(navigator.platform);
$('run-key').textContent = MAC ? '⌘ ↵' : 'Ctrl ↵';

/** The spec in the editor: which file it is and the example it started as, if any. */
let current = { file: EXAMPLES[0].file, example: EXAMPLES[0] };

// ── The checker ─────────────────────────────────────────────────────────────────────────────

/** spock's module, compiled once; null where this browser can't compile it on the page. */
const compiled = (
  WebAssembly.compileStreaming
    ? WebAssembly.compileStreaming(fetch(WASM))
    : fetch(WASM).then((r) => r.arrayBuffer()).then((b) => WebAssembly.compile(b))
).catch(() => null);

let worker = null;
/** Resolves once the Worker has spock; rejects with why it couldn't. */
let ready = null;
/** The check under way: its id, start, model and the timer that shows its time. */
let running = null;
let nextId = 1;

function start() {
  const w = new Worker('/try/worker.js', { type: 'module' });
  worker = w;
  ready = new Promise((resolve, reject) => {
    w.onmessage = ({ data }) => {
      if (data.type === 'ready') resolve();
      else if (data.type === 'failed') reject(new Error(data.message));
    };
    w.onerror = (event) => {
      event.preventDefault();
      reject(new Error(event.message || 'its Worker failed to start'));
    };
    compiled.then((module) => {
      try {
        w.postMessage({ type: 'init', module });
      } catch {
        // A browser that can't send a compiled module to a Worker: it fetches its own.
        w.postMessage({ type: 'init', module: null });
      }
    });
  });
  ready.catch(() => {});
}

start();
ready.then(
  () => {
    runButton.disabled = false;
    // Unless the page has something to say already, such as a link it couldn't read.
    if (!running && !status.className) say(`Ready. ${MAC ? '⌘' : 'Ctrl'} ↵ checks the model.`);
  },
  (error) => say(`Couldn’t start spock in this browser: ${error.message}`, 'fault'),
);

async function check() {
  if (running) stop(false);
  const id = nextId++;
  const model = modelSelect.value || undefined;
  const text = source.value;
  running = { id, started: performance.now(), model, timer: 0 };
  cancelButton.hidden = false;
  say(`Checking ${model ?? 'the spec'}…`);
  // The time ticks outside the live region, so a screen reader announces only the start and the end.
  const tick = () => {
    if (running?.id === id) clock.textContent = seconds(performance.now() - running.started);
  };
  tick();
  running.timer = setInterval(tick, 100);
  try {
    await ready;
  } catch (error) {
    finish(id);
    say(`Couldn’t start spock in this browser: ${error.message}`, 'fault');
    // The next Check tries again, with a new Worker: the failure may have been the network's.
    worker.terminate();
    start();
    return;
  }
  if (running?.id !== id) return;
  const w = worker;
  w.onmessage = ({ data }) => {
    if (data.id !== id || running?.id !== id) return;
    finish(id);
    if (data.type === 'report') show(data.report, data.ms, text);
    else crashed(data);
  };
  w.onerror = (event) => {
    event.preventDefault();
    if (running?.id !== id) return;
    finish(id);
    crashed({ name: 'Error', message: event.message || 'the Worker stopped', ms: 0 });
  };
  w.postMessage({
    type: 'check',
    id,
    source: text,
    options: { path: current.file, model, maxDistinct: Number(limitSelect.value) },
  });
}

/** Ends the check under way, by ending its Worker: spock can't be stopped from outside. */
function stop(cancelled = true) {
  if (!running) return;
  const took = performance.now() - running.started;
  const id = running.id;
  worker.terminate();
  finish(id);
  start();
  if (cancelled) say(`Cancelled after ${seconds(took)}.`);
}

function finish(id) {
  if (running?.id !== id) return;
  clearInterval(running.timer);
  running = null;
  cancelButton.hidden = true;
}

/**
 * Shows what a check that gave no report threw, and starts a new Worker: the old one's memory
 * goes with it, which after a trap is everything the check had allocated.
 */
function crashed({ name, message, ms }) {
  const trap = name === 'RuntimeError' || /unreachable|out of memory|memory access/i.test(message);
  const stack = name === 'RangeError' && /JavaScript engine's stack/.test(message);
  const lines = trap
    ? [
        `error: spock stopped with a WebAssembly trap (${message})`,
        'This usually means the check ran out of memory in this tab: stop at fewer states, or',
        'install spock and run `spock check`, which has the whole machine.',
      ]
    : [`error: ${message}`];
  output.innerHTML = paintReport(lines.join('\n'));
  if (trap) say(`✗ spock ran out of memory in this tab after ${seconds(ms)}`, 'fault');
  else if (stack) say('✗ the spec nests deeper than this browser can check', 'fault');
  else say(`✗ spock stopped after ${seconds(ms)}`, 'fault');
  mark(null);
  worker.terminate();
  start();
}

// ── Reports ─────────────────────────────────────────────────────────────────────────────────

/** Shows a report: what `spock check` prints, from spock itself where it says, else from the JSON. */
function show(report, ms, checked) {
  let text = typeof report.text === 'string' ? report.text : printed(report, checked, ms);
  if (!report.seconds) text = text.replace(/ generated in [0-9.]+ s\)/, ` generated in ${seconds(ms)})`);
  output.innerHTML = paintReport(text.trimEnd());
  output.scrollTop = 0;
  const kind = report.outcome?.kind;
  const states = `${count(report.distinct)} distinct state${report.distinct === 1 ? '' : 's'}`;
  if (kind === 'ok') say(`✓ ${report.model}: ok · ${states} · depth ${report.depth} · ${seconds(ms)}`, 'ok');
  else if (kind === 'error') say(`✗ ${firstLine(report.outcome.message)}`, 'fault');
  else say(`✗ ${headline(report)} · ${states} · ${seconds(ms)}`, 'fault');
  // Where the report is under the spec, bring it into view.
  if (matchMedia('(max-width: 860px)').matches) document.querySelector('.report').scrollIntoView({ behavior: 'smooth' });
  const at = /-->\s+(.+?):(\d+):(\d+)/.exec(text);
  mark(at && at[1] === current.file && checked === source.value ? Number(at[2]) : null);
}

function headline({ outcome }) {
  switch (outcome.kind) {
    case 'invariant': return `invariant ${outcome.name} is violated`;
    case 'step_property': return `step property ${outcome.name} is violated`;
    case 'property': return `temporal property ${outcome.name} is violated`;
    case 'assumption': return `assumption ${outcome.name} is false`;
    case 'deadlock': return 'deadlock';
    default: return outcome.kind;
  }
}

/**
 * What `spock check` prints for `report`, as near as its JSON allows (spock_report's `check`),
 * for a build of spock that doesn't say it: the JSON doesn't tell a set or a sequence from a
 * tuple, or the name of the initial action.
 */
function printed(report, text, ms) {
  const { outcome } = report;
  const out = [];
  const states = (n) => `${n} state${n === 1 ? '' : 's'}`;
  const behavior = (what) => {
    out.push(`${what}, ${states(report.trace.length)}:`);
    out.push(...steps(report.trace));
  };
  if (outcome.kind === 'error') {
    out.push(`error: ${outcome.message}`, ...snippet(text, outcome.location));
    if (report.trace.length) behavior('while exploring the last state of');
  } else if (outcome.kind !== 'ok') {
    out.push(`error: ${headline(report)}`, ...snippet(text, functionAt(text, outcome.name)));
    if (outcome.kind === 'invariant') behavior('a shortest behavior to a state that violates it');
    if (outcome.kind === 'step_property') behavior('a shortest behavior whose last step violates it');
    if (outcome.kind === 'deadlock') behavior('a shortest behavior to a state with no successor');
    if (outcome.kind === 'property') {
      const n = report.trace.length;
      const then = report.back_to != null ? `, then back to state ${report.back_to + 1} forever` : '';
      out.push(`a behavior that violates it, ${states(n)}${then}:`, ...steps(report.trace));
      if (report.back_to != null) {
        const step = report.back_step ? call(report.back_step) : 'a stutter';
        out.push(`  back to ${report.back_to + 1}: ${step}`);
      }
    }
  }
  if (report.model && (outcome.kind !== 'error' || report.generated > 0)) {
    const ok = outcome.kind === 'ok' ? 'ok, ' : '';
    out.push(
      `${report.model}: ${ok}${count(report.distinct)} distinct states, depth ${report.depth} ` +
        `(${count(report.generated)} generated in ${seconds(ms)})${ok ? ' 🖖' : ''}`,
    );
  }
  if (report.unchecked?.length)
    out.push(`warning: the check stopped before liveness, so it didn't check all of ${report.unchecked.join(', ')}`);
  return out.join('\n');
}

/** A behavior's states: the first whole, then what each step changes. */
function steps(trace) {
  const out = [];
  const width = String(trace.length).length;
  trace.forEach((step, i) => {
    out.push(`  ${String(i + 1).padStart(width)}  ${step.action ? call(step) : 'init'}`);
    const before = i > 0 ? trace[i - 1].state : null;
    for (const [field, value] of Object.entries(step.state)) {
      for (const line of changes(field, before?.[field], value, before === null))
        out.push(`${' '.repeat(width + 6)}${line}`);
    }
  });
  return out;
}

function changes(field, was, now, whole) {
  if (whole) return [`${field} = ${value(now)}`];
  if (JSON.stringify(was) === JSON.stringify(now)) return [];
  if (pairs(was) && pairs(now) && was.length === now.length && was.every((p, i) => same(p[0], now[i][0])))
    return now.flatMap(([k, v], i) => (same(was[i][1], v) ? [] : [`${field}[${value(k)}] = ${value(v)}`]));
  return [`${field} = ${value(now)}`];
}

const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const call = ({ action, args }) => (args.length ? `${action}(${args.map(value).join(', ')})` : action);

/** Whether a JSON value is a map's: pairs whose keys are plain and differ. */
function pairs(v) {
  if (!Array.isArray(v) || v.length === 0) return false;
  if (!v.every((p) => Array.isArray(p) && p.length === 2 && (p[0] === null || typeof p[0] !== 'object'))) return false;
  return new Set(v.map((p) => JSON.stringify(p[0]))).size === v.length;
}

function value(v) {
  if (v === null) return 'null';
  if (typeof v !== 'object') return String(v);
  if (Array.isArray(v)) {
    if (pairs(v)) return `{${v.map(([k, x]) => `${value(k)} -> ${value(x)}`).join(', ')}}`;
    return `[${v.map(value).join(', ')}]`;
  }
  const keys = Object.keys(v);
  if (keys.length === 1 && /^[A-Z]/.test(keys[0])) {
    const inner = v[keys[0]];
    if (Array.isArray(inner)) return `${keys[0]}(${inner.map(value).join(', ')})`;
    if (inner && typeof inner === 'object') return `${keys[0]} ${value(inner)}`;
    return `${keys[0]}(${value(inner)})`;
  }
  return `{ ${keys.map((k) => `${k}: ${value(v[k])}`).join(', ')} }`;
}

/** Where `fn name` is in `text`, for a property named `Type::name`. */
function functionAt(text, name = '') {
  const short = name.split('::').pop();
  const lines = text.split('\n');
  for (let i = 0; i < lines.length; i++) {
    const at = lines[i].search(new RegExp(`\\bfn\\s+${short}\\b`));
    if (at >= 0) return { file: current.file, line: i + 1, column: lines[i].indexOf(short, at) + 1 };
  }
  return null;
}

/** The lines `spock check` shows the source at a location with. */
function snippet(text, at) {
  if (!at) return [];
  const line = text.split('\n')[at.line - 1] ?? '';
  const pad = ' '.repeat(String(at.line).length);
  return [
    `${pad}--> ${at.file}:${at.line}:${at.column}`,
    `${pad} |`,
    `${at.line} | ${line}`,
    `${pad} | ${' '.repeat(Math.max(0, at.column - 1))}^`,
  ];
}

/** A report's text, highlighted as the landing page's terminals are, with its locations as links. */
function paintReport(text) {
  return text
    .split('\n')
    .map((line) => {
      const e = esc(line);
      const loc = /^(\s*)--> (.+?):(\d+):(\d+)$/.exec(line);
      if (loc)
        return `<span class="d">${esc(loc[1])}--> </span><a class="loc" href="#" data-line="${loc[3]}" data-column="${loc[4]}">${esc(`${loc[2]}:${loc[3]}:${loc[4]}`)}</a>`;
      if (line.startsWith('error:')) return `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      if (line.startsWith('warning:')) return `<span class="w">warning:</span>${esc(line.slice(8))}`;
      if (line.startsWith('🖖 "')) return `<span class="q">${e}</span>`;
      if (line.includes(' 🖖')) return `<span class="ok">${e}</span>`;
      if (/^\s*(\||[0-9]+ \|)/.test(line) || /^\s+\^+$/.test(line)) return `<span class="d">${e}</span>`;
      if (/^\s+[0-9]+ {2}\S/.test(line) || /^\s+back to /.test(line)) return `<span class="st">${e}</span>`;
      return e;
    })
    .join('\n');
}

output.addEventListener('click', (event) => {
  const link = event.target.closest('a.loc');
  if (!link) return;
  event.preventDefault();
  jump(Number(link.dataset.line), Number(link.dataset.column));
});

// ── The editor ──────────────────────────────────────────────────────────────────────────────

const KEYWORDS =
  /\b(use|const|type|enum|struct|impl|fn|action|spec|model|let|require|any|all|in|if|else|match|for|self|Self|true|false|via)\b/g;

/** The line spock pointed at, marked until the spec changes. */
let marked = null;

function repaint() {
  const lines = source.value.split('\n');
  paint.innerHTML =
    lines
      .map((line, i) => {
        const c = line.indexOf('//');
        const code = c < 0 ? line : line.slice(0, c);
        let html = esc(code).replace(KEYWORDS, '<span class="k">$1</span>');
        if (c >= 0) html += `<span class="c">${esc(line.slice(c))}</span>`;
        return i + 1 === marked ? `<span class="hit">${html || ' '}</span>` : html;
      })
      .join('\n') + '\n';
  let numbers = '';
  for (let i = 1; i <= lines.length; i++) numbers += i === marked ? `<b>${i}</b>\n` : `${i}\n`;
  gutter.innerHTML = numbers;
  scrolled();
}

function scrolled() {
  paintPre.scrollTop = source.scrollTop;
  paintPre.scrollLeft = source.scrollLeft;
  gutter.scrollTop = source.scrollTop;
}

function mark(line) {
  marked = line;
  repaint();
}

function jump(line, column) {
  const lines = source.value.split('\n');
  let at = 0;
  for (let i = 0; i < line - 1 && i < lines.length; i++) at += lines[i].length + 1;
  at += Math.max(0, column - 1);
  source.focus();
  source.setSelectionRange(at, at);
  const height = parseFloat(getComputedStyle(source).lineHeight) || 20;
  source.scrollTop = Math.max(0, (line - 1) * height - source.clientHeight / 3);
  scrolled();
}

/** Types `text` at the caret, keeping the editor's undo history where the browser can. */
function type(text) {
  if (!document.execCommand('insertText', false, text)) {
    source.setRangeText(text, source.selectionStart, source.selectionEnd, 'end');
    source.dispatchEvent(new Event('input'));
  }
}

/** After Escape, Tab leaves the editor instead of indenting, as in other code editors. */
let escaped = false;

source.addEventListener('keydown', (event) => {
  if (event.key === 'Escape') {
    escaped = true;
    return;
  }
  if (event.key === 'Tab' && !escaped && !event.metaKey && !event.ctrlKey && !event.altKey) {
    event.preventDefault();
    indent(event.shiftKey);
  } else if (event.key === 'Enter' && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
    event.preventDefault();
    const before = source.value.slice(0, source.selectionStart);
    const line = before.slice(before.lastIndexOf('\n') + 1);
    const lead = /^\s*/.exec(line)[0];
    type(`\n${lead}${/[{([]\s*$/.test(line) ? '    ' : ''}`);
  }
  escaped = false;
});

/** Indents the lines of the selection by four spaces, or at a caret types them; with Shift, dedents. */
function indent(out) {
  const { selectionStart: from, selectionEnd: to, value: text } = source;
  if (!out && from === to) return type('    ');
  const first = text.lastIndexOf('\n', from - 1) + 1;
  const last = to > from && text[to - 1] === '\n' ? to - 1 : to;
  const block = text.slice(first, last);
  const changed = block
    .split('\n')
    .map((l) => (out ? l.replace(/^ {1,4}/, '') : `    ${l}`))
    .join('\n');
  source.setSelectionRange(first, last);
  type(changed);
  source.setSelectionRange(first, first + changed.length);
}

source.addEventListener('scroll', scrolled);

let edited = 0;
source.addEventListener('input', () => {
  marked = null;
  repaint();
  clearTimeout(edited);
  edited = setTimeout(() => {
    models();
    save();
  }, 250);
});

// ── Examples, models, drafts and links ──────────────────────────────────────────────────────

/** Fills the model picker from the spec's `model` items, keeping the choice where it can. */
function models(prefer) {
  const names = [...source.value.matchAll(/^\s*model\s+([A-Za-z_][A-Za-z0-9_]*)/gm)].map((m) => m[1]);
  const keep = prefer ?? modelSelect.value;
  modelSelect.replaceChildren(
    ...(names.length ? names : ['']).map((name) => {
      const option = document.createElement('option');
      option.value = name;
      option.textContent = name || 'no model';
      return option;
    }),
  );
  modelSelect.disabled = names.length === 0;
  modelSelect.value = names.includes(keep) ? keep : names.includes(current.example?.model) ? current.example.model : names[0] ?? '';
}

function load({ text, file, model, example }) {
  // A check under way is of the spec this replaces: its report would land under the new one.
  if (running) stop(false);
  current = { file, example };
  source.value = text;
  source.scrollTop = 0;
  source.scrollLeft = 0;
  fileName.textContent = file;
  blurb.textContent = example?.blurb ?? '';
  if (example) exampleSelect.value = example.id;
  marked = null;
  repaint();
  models(model);
}

const editedFromExample = () => current.example && source.value !== current.example.source;

exampleSelect.addEventListener('change', () => {
  const example = EXAMPLES.find((e) => e.id === exampleSelect.value);
  if (editedFromExample() && !confirm(`Replace your edits with the ${example.title} example?`)) {
    exampleSelect.value = current.example.id;
    return;
  }
  load({ text: example.source, file: example.file, model: example.model, example });
  save();
  history.replaceState(null, '', location.pathname);
  output.innerHTML = '';
  if (!running) say(`${example.title}. ${MAC ? '⌘' : 'Ctrl'} ↵ checks ${example.model}.`);
});

modelSelect.addEventListener('change', save);

function save() {
  try {
    localStorage.setItem(
      DRAFT,
      JSON.stringify({ text: source.value, file: current.file, model: modelSelect.value, example: current.example?.id }),
    );
  } catch {
    // Private windows may refuse storage; the draft is a convenience.
  }
}

function restore() {
  try {
    const draft = JSON.parse(localStorage.getItem(DRAFT) ?? 'null');
    if (!draft || typeof draft.text !== 'string') return false;
    const example = EXAMPLES.find((e) => e.id === draft.example);
    load({ text: draft.text, file: draft.file || 'spec.spock', model: draft.model, example });
    return true;
  } catch {
    return false;
  }
}

/**
 * A link to the spec as it is: an example by name, or the text compressed into the hash. None
 * for a spec bigger than a link carries.
 */
async function link() {
  const params = new URLSearchParams();
  const example = current.example;
  if (example && source.value === example.source) params.set('example', example.id);
  else {
    const packed = await pack(source.value);
    if (packed === null) return null;
    params.set('file', current.file);
    params.set('spec', packed);
  }
  if (modelSelect.value && modelSelect.value !== example?.model) params.set('model', modelSelect.value);
  return `${location.origin}${location.pathname}#${params}`;
}

async function fromLink() {
  const params = new URLSearchParams(location.hash.slice(1));
  const example = EXAMPLES.find((e) => e.id === params.get('example'));
  if (example) {
    load({ text: example.source, file: example.file, model: params.get('model') ?? example.model, example });
    return true;
  }
  const spec = params.get('spec');
  if (!spec) return false;
  try {
    const text = await unpack(spec);
    const file = /^[\w.-]{1,64}\.spock$/.test(params.get('file') ?? '') ? params.get('file') : 'spec.spock';
    load({ text, file, model: params.get('model') ?? undefined, example: null });
    blurb.textContent = 'From a shared link.';
    return true;
  } catch {
    say('✗ That link’s spec couldn’t be read.', 'fault');
    return false;
  }
}

shareButton.addEventListener('click', async () => {
  const url = await link();
  if (url === null) {
    shareButton.textContent = 'Too big to share';
    setTimeout(() => (shareButton.textContent = 'Share'), 2000);
    return;
  }
  history.replaceState(null, '', url);
  let copied = false;
  try {
    await navigator.clipboard.writeText(url);
    copied = true;
  } catch {
    // The address bar has the link either way.
  }
  shareButton.textContent = copied ? 'Link copied' : 'Link in address bar';
  setTimeout(() => (shareButton.textContent = 'Share'), 2000);
});

// Another link opened in this tab: its spec replaces this one, and this one's report goes.
window.addEventListener('hashchange', async () => {
  if (!(await fromLink())) return;
  output.innerHTML = '';
  if (!running) say(`Loaded from the link. ${MAC ? '⌘' : 'Ctrl'} ↵ checks ${modelSelect.value || 'it'}.`);
});

// ── Keys and start ──────────────────────────────────────────────────────────────────────────

runButton.addEventListener('click', check);
cancelButton.addEventListener('click', () => stop());
document.addEventListener('keydown', (event) => {
  if (event.key === 'Enter' && (event.metaKey || event.ctrlKey)) {
    event.preventDefault();
    if (!runButton.disabled) check();
  } else if (event.key === 'Escape' && running) {
    event.preventDefault();
    stop();
  }
});

function say(text, tone = '') {
  said.textContent = text;
  clock.textContent = '';
  status.className = tone;
}

const count = (n) => Number(n).toLocaleString('en-US');
const seconds = (ms) => (ms < 1000 ? `${Math.round(ms)} ms` : `${(ms / 1000).toFixed(ms < 10_000 ? 2 : 1)} s`);
const firstLine = (s) => String(s).split('\n')[0];

function esc(s) {
  return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}

if (!(await fromLink())) {
  if (!restore()) {
    repaint();
    models(EXAMPLES[0].model);
  }
}

fetch('/try/pkg/build.json')
  .then((r) => (r.ok ? r.json() : null))
  .then((build) => {
    if (!build?.version) return;
    document.title = `spock ${build.version} playground`;
    const version = $('version');
    if (version) version.textContent = `spock ${build.version}`;
  })
  .catch(() => {});
