// Copy button: the agent prompt.
for (const button of document.querySelectorAll('[data-copy]')) {
  const toast = button.parentElement?.querySelector('.copy-toast');
  let timer;
  button.addEventListener('click', async () => {
    const text = button.dataset.copy;
    let copied = false;
    try {
      await navigator.clipboard.writeText(text);
      copied = true;
    } catch {
      const field = Object.assign(document.createElement('textarea'), { value: text });
      field.style.cssText = 'position:fixed;left:-9999px;opacity:0';
      document.body.append(field);
      field.select();
      copied = document.execCommand('copy');
      field.remove();
    }
    if (!toast) return;
    toast.textContent = copied ? button.dataset.toast || 'Copied' : 'Couldn’t copy. Select the text and copy it instead.';
    toast.hidden = false;
    clearTimeout(timer);
    timer = setTimeout(() => (toast.hidden = true), 2500);
  });
}

// Step lists beside a window (the walkthrough and the trace hooks). Arrow keys move between steps.
for (const list of document.querySelectorAll('.steps[role="tablist"]')) {
  const tabs = [...list.querySelectorAll('[role="tab"]')];
  const show = (tab) => {
    for (const t of tabs) {
      const on = t === tab;
      t.setAttribute('aria-selected', String(on));
      t.tabIndex = on ? 0 : -1;
      document.getElementById(t.getAttribute('aria-controls')).hidden = !on;
    }
  };
  for (const tab of tabs) {
    tab.addEventListener('click', () => show(tab));
    tab.addEventListener('keydown', (e) => {
      const i = tabs.indexOf(tab);
      const to = { ArrowDown: i + 1, ArrowRight: i + 1, ArrowUp: i - 1, ArrowLeft: i - 1, Home: 0, End: tabs.length - 1 }[e.key];
      if (to === undefined) return;
      e.preventDefault();
      const next = tabs[(to + tabs.length) % tabs.length];
      show(next);
      next.focus();
    });
  }
}

// The bar card's comparisons.
const modeButtons = [...document.querySelectorAll('.mode-btn')];
for (const btn of modeButtons) {
  btn.addEventListener('click', () => {
    const mode = btn.dataset.mode;
    for (const b of modeButtons) b.setAttribute('aria-pressed', String(b === btn));
    for (const el of document.querySelectorAll('[data-mode-panel]')) el.hidden = el.dataset.modePanel !== mode;
    for (const el of document.querySelectorAll('[data-mode-title]')) el.hidden = el.dataset.modeTitle !== mode;
    for (const el of document.querySelectorAll('[data-mode-sub]')) el.hidden = el.dataset.modeSub !== mode;
  });
}
