// Copy buttons: the agent prompt and the install commands.
async function copy(text) {
  try {
    await navigator.clipboard.writeText(text);
    return true;
  } catch {
    const field = Object.assign(document.createElement('textarea'), { value: text });
    field.style.cssText = 'position:fixed;left:-9999px;opacity:0';
    document.body.append(field);
    field.select();
    const ok = document.execCommand('copy');
    field.remove();
    return ok;
  }
}

for (const button of document.querySelectorAll('[data-copy]')) {
  const toast = button.closest('.copyable')?.querySelector('.toast');
  let timer;
  button.addEventListener('click', async () => {
    const ok = await copy(button.dataset.copy);
    if (!toast) return;
    toast.textContent = ok ? button.dataset.toast || 'Copied.' : 'Couldn’t copy. Select the text and copy it instead.';
    toast.hidden = false;
    clearTimeout(timer);
    timer = setTimeout(() => (toast.hidden = true), 2400);
  });
}

// Install: cargo, npm, or curl, per widget.
for (const box of document.querySelectorAll('.install')) {
  const cmd = box.querySelector('.install-cmd');
  const copyButton = box.querySelector('.install-copy');
  const vias = [...box.querySelectorAll('.via')];
  for (const via of vias) {
    via.addEventListener('click', () => {
      for (const v of vias) v.setAttribute('aria-pressed', String(v === via));
      cmd.textContent = via.dataset.installCmd;
      copyButton.dataset.copy = via.dataset.installCmd;
    });
  }
}

// Trace hooks: one language at a time.
const langs = [...document.querySelectorAll('.lang-list [role="tab"]')];
const hookPanels = langs.map((t) => document.getElementById(t.getAttribute('aria-controls')));

function showLang(index, focus) {
  langs.forEach((tab, i) => {
    const on = i === index;
    tab.setAttribute('aria-selected', String(on));
    tab.tabIndex = on ? 0 : -1;
    hookPanels[i].dataset.active = String(on);
  });
  if (focus) langs[index].focus();
}

langs.forEach((tab, i) => {
  tab.addEventListener('click', () => showLang(i, false));
  tab.addEventListener('keydown', (e) => {
    const step = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[e.key];
    if (e.key === 'Home') { e.preventDefault(); showLang(0, true); }
    else if (e.key === 'End') { e.preventDefault(); showLang(langs.length - 1, true); }
    else if (step) { e.preventDefault(); showLang((i + step + langs.length) % langs.length, true); }
  });
});

// The loop: tabs, arrow keys, and 1-4 anywhere on the page.
const tabs = [...document.querySelectorAll('.tabs [role="tab"]')];
const panels = tabs.map((t) => document.getElementById(t.getAttribute('aria-controls')));

for (const panel of panels) {
  panel.querySelectorAll('.l').forEach((line, i) => line.style.setProperty('--i', String(Math.min(i, 40))));
}

function show(index, focus) {
  if (index < 0 || index >= tabs.length) return;
  tabs.forEach((tab, i) => {
    const on = i === index;
    tab.setAttribute('aria-selected', String(on));
    tab.tabIndex = on ? 0 : -1;
    panels[i].dataset.active = String(on);
    panels[i].classList.remove('printing');
  });
  const panel = panels[index];
  void panel.offsetWidth;
  panel.classList.add('printing');
  if (focus) tabs[index].focus();
}

tabs.forEach((tab, i) => {
  tab.addEventListener('click', () => show(i, false));
  tab.addEventListener('keydown', (e) => {
    const step = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[e.key];
    if (e.key === 'Home') { e.preventDefault(); show(0, true); }
    else if (e.key === 'End') { e.preventDefault(); show(tabs.length - 1, true); }
    else if (step) { e.preventDefault(); show((i + step + tabs.length) % tabs.length, true); }
  });
});

document.addEventListener('keydown', (e) => {
  if (e.metaKey || e.ctrlKey || e.altKey || e.defaultPrevented) return;
  const el = document.activeElement;
  if (el && (el.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(el.tagName))) return;
  const n = Number(e.key);
  if (n >= 1 && n <= tabs.length) show(n - 1, false);
});
