// Interactive progression, keyboard navigation, reading mode, and localStorage persistence
// for *The Little Checker*. Zero dependencies, synchronous updates, strict-CSP safe.
(() => {
  const STORAGE_KEY = 'spock:little-checker:v1';

  /** @returns {{ mode: 'interactive' | 'reading', done: Record<string, string[]> }} */
  function loadState() {
    try {
      const raw = localStorage.getItem(STORAGE_KEY);
      if (!raw) return { mode: 'interactive', done: {} };
      const parsed = JSON.parse(raw);
      return {
        mode: parsed.mode === 'reading' ? 'reading' : 'interactive',
        done: parsed.done && typeof parsed.done === 'object' ? parsed.done : {},
      };
    } catch {
      return { mode: 'interactive', done: {} };
    }
  }

  function saveState(state) {
    try {
      localStorage.setItem(STORAGE_KEY, JSON.stringify(state));
    } catch {
      // Ignore private-mode / quota errors gracefully.
    }
  }

  const state = loadState();
  const body = document.body;
  const chapterSlug = body.dataset.chapter || null;
  const frames = [...document.querySelectorAll('.qa.frame')];
  const revealables = [...document.querySelectorAll('.revealable')];
  const modeButtons = [...document.querySelectorAll('[data-toggle-mode]')];
  const progText = document.querySelector('[data-prog-text]');
  const progFill = document.querySelector('[data-prog-fill]');
  const resetBtn = document.querySelector('[data-reset-chapter]');
  const rail = document.getElementById('book-rail');
  const backdrop = document.querySelector('.rail-backdrop');
  const keysDialog = document.getElementById('keys-dialog');
  const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  let activeIndex = 0;

  function doneSetFor(slug) {
    const arr = state.done[slug];
    return new Set(Array.isArray(arr) ? arr : []);
  }

  function updateTocAndCover() {
    let totalDone = 0;
    let totalAll = 0;
    let firstIncompleteHref = null;
    let firstIncompleteLabel = null;

    for (const link of document.querySelectorAll('[data-toc-slug]')) {
      const slug = link.dataset.tocSlug;
      const total = Number(link.dataset.tocTotal || 0);
      const count = Math.min(doneSetFor(slug).size, total);
      totalDone += count;
      totalAll += total;
      const stat = link.querySelector('.toc-stat');
      if (stat) stat.textContent = count >= total && total > 0 ? `${count}/${total} ✓` : `${count}/${total}`;
      link.classList.toggle('is-done', count >= total && total > 0);
      if (!firstIncompleteHref && count < total) {
        firstIncompleteHref = link.getAttribute('href');
        const num = link.querySelector('.toc-num')?.textContent || '';
        firstIncompleteLabel = count > 0 ? `Continue Chapter ${num} →` : `Start Chapter ${num} →`;
      }
    }

    for (const row of document.querySelectorAll('[data-index-slug]')) {
      const slug = row.dataset.indexSlug;
      const total = Number(row.dataset.indexTotal || 0);
      const count = Math.min(doneSetFor(slug).size, total);
      const badge = row.querySelector('[data-index-prog]');
      if (badge) badge.textContent = count >= total && total > 0 ? `${count} / ${total} ✓` : `${count} / ${total}`;
      row.classList.toggle('is-done', count >= total && total > 0);
    }

    const overall = document.querySelector('[data-overall-prog]');
    if (overall && totalAll > 0) {
      overall.textContent = `${totalDone} / ${totalAll} frames answered`;
    }

    const cta = document.querySelector('[data-continue-cta]');
    if (cta && totalDone > 0 && firstIncompleteHref && firstIncompleteLabel) {
      cta.setAttribute('href', firstIncompleteHref);
      cta.textContent = firstIncompleteLabel;
    } else if (cta && totalDone >= totalAll && totalAll > 0) {
      cta.textContent = 'Revisit Chapter 1 →';
    }
  }

  function applyReadingMode() {
    const reading = state.mode === 'reading';
    body.classList.toggle('reading-mode', reading);
    for (const btn of modeButtons) {
      btn.setAttribute('aria-pressed', String(reading));
      if (btn.classList.contains('topbar-mode')) {
        btn.textContent = reading ? 'Quiz mode' : 'Read all';
      }
    }
  }

  function renderChapter() {
    if (!chapterSlug) return;
    const done = doneSetFor(chapterSlug);
    const total = frames.length;

    // Determine highest unlocked index: first unanswered frame (or hash target).
    let highestUnlocked = 0;
    for (let i = 0; i < total; i += 1) {
      const id = frames[i].dataset.frameId;
      if (done.has(id)) {
        highestUnlocked = Math.min(i + 1, total - 1);
      } else {
        highestUnlocked = i;
        break;
      }
    }

    // If URL hash points to a later frame, unlock up to it so permalinks always work.
    const hashId = window.location.hash.replace(/^#/, '');
    if (hashId) {
      const targetIdx = frames.findIndex((f) => f.dataset.frameId === hashId);
      if (targetIdx > highestUnlocked) highestUnlocked = targetIdx;
    }

    if (activeIndex > highestUnlocked) activeIndex = highestUnlocked;

    frames.forEach((frame, i) => {
      const id = frame.dataset.frameId;
      const isDone = done.has(id);
      const isUnlocked = i <= highestUnlocked;
      const quiz = frame.querySelector('.quiz');
      const answer = frame.querySelector('.answer');

      frame.classList.toggle('is-answered', isDone);
      frame.classList.toggle('is-locked', !isUnlocked);
      frame.classList.toggle('is-active', isUnlocked && !isDone && i === activeIndex);

      if (quiz) quiz.hidden = isDone;
      if (answer) answer.hidden = !isDone;
    });

    // Reveal laws / interludes / exhibits once the preceding Q&A frame has been answered.
    revealables.forEach((el) => {
      const after = Number(el.dataset.afterQa ?? -1);
      const unlocked =
        after < 0 ||
        (frames[after] && done.has(frames[after].dataset.frameId)) ||
        after < highestUnlocked;
      el.classList.toggle('is-locked', !unlocked);
    });

    const completed = frames.filter((f) => done.has(f.dataset.frameId)).length;
    if (progText) progText.textContent = `${completed} / ${total}`;
    if (progFill) progFill.style.width = total > 0 ? `${Math.round((completed / total) * 100)}%` : '0%';
    if (resetBtn) resetBtn.hidden = completed === 0;
  }

  function focusFrame(idx, scroll = true) {
    if (idx < 0 || idx >= frames.length) return;
    if (frames[idx].classList.contains('is-locked') && state.mode !== 'reading') return;
    activeIndex = idx;
    renderChapter();
    if (scroll) {
      frames[idx].scrollIntoView({ behavior: reducedMotion ? 'auto' : 'smooth', block: 'center' });
    }
  }

  function renderHint(el, raw) {
    // Render inline `code` and *em* safely via DOM nodes (no innerHTML).
    el.textContent = '';
    const parts = raw.split(/(`[^`]+`|\*\*[^*]+\*\*|\*[^*]+\*)/g);
    for (const part of parts) {
      if (!part) continue;
      if (part.startsWith('`') && part.endsWith('`') && part.length >= 2) {
        const code = document.createElement('code');
        code.textContent = part.slice(1, -1);
        el.append(code);
      } else if (part.startsWith('**') && part.endsWith('**') && part.length >= 4) {
        const strong = document.createElement('strong');
        strong.textContent = part.slice(2, -2);
        el.append(strong);
      } else if (part.startsWith('*') && part.endsWith('*') && part.length >= 2) {
        const em = document.createElement('em');
        em.textContent = part.slice(1, -1);
        el.append(em);
      } else {
        el.append(document.createTextNode(part));
      }
    }
    el.hidden = false;
  }

  function pickChoice(frame, btn) {
    if (!chapterSlug || btn.disabled) return;
    const idx = Number(frame.dataset.frameIndex);
    const id = frame.dataset.frameId;
    const hintEl = frame.querySelector('.hint');

    if (btn.dataset.correct === 'true') {
      const done = doneSetFor(chapterSlug);
      done.add(id);
      state.done[chapterSlug] = [...done];
      saveState(state);
      if (hintEl) hintEl.hidden = true;
      const nextIdx = Math.min(idx + 1, frames.length - 1);
      activeIndex = nextIdx;
      renderChapter();
      updateTocAndCover();
      // Gently bring the newly revealed answer & next question into comfortable view.
      const target = idx + 1 < frames.length ? frames[idx + 1] : frame;
      const rect = target.getBoundingClientRect();
      if (rect.bottom > window.innerHeight - 40 || rect.top < 60) {
        target.scrollIntoView({ behavior: reducedMotion ? 'auto' : 'smooth', block: 'center' });
      }
      return;
    }

    btn.classList.add('is-wrong');
    btn.disabled = true;
    if (hintEl) {
      renderHint(hintEl, btn.dataset.hint || 'Not quite — try another answer!');
    }
  }

  // Click handlers on choices.
  for (const frame of frames) {
    frame.addEventListener('click', (e) => {
      const btn = e.target.closest('.choice');
      if (btn) {
        pickChoice(frame, btn);
        return;
      }
      const idx = Number(frame.dataset.frameIndex);
      if (!frame.classList.contains('is-locked')) {
        activeIndex = idx;
        renderChapter();
      }
    });
  }

  // Reading mode toggle.
  for (const btn of modeButtons) {
    btn.addEventListener('click', () => {
      state.mode = state.mode === 'reading' ? 'interactive' : 'reading';
      saveState(state);
      applyReadingMode();
    });
  }

  // Reset chapter progress (destructive -> explicit confirm).
  if (resetBtn && chapterSlug) {
    resetBtn.addEventListener('click', () => {
      if (!window.confirm('Reset your answered frames in this chapter?')) return;
      delete state.done[chapterSlug];
      saveState(state);
      activeIndex = 0;
      for (const frame of frames) {
        for (const btn of frame.querySelectorAll('.choice')) {
          btn.disabled = false;
          btn.classList.remove('is-wrong');
        }
        const hint = frame.querySelector('.hint');
        if (hint) hint.hidden = true;
      }
      renderChapter();
      updateTocAndCover();
      frames[0]?.scrollIntoView({ behavior: reducedMotion ? 'auto' : 'smooth', block: 'center' });
    });
  }

  // Mobile drawer.
  function setDrawer(open) {
    if (!rail || !backdrop) return;
    rail.classList.toggle('is-open', open);
    backdrop.hidden = !open;
  }
  document.querySelector('[data-open-drawer]')?.addEventListener('click', () => setDrawer(true));
  for (const el of document.querySelectorAll('[data-close-drawer]')) {
    el.addEventListener('click', () => setDrawer(false));
  }

  // Keyboard shortcuts modal.
  function setKeys(open) {
    if (!keysDialog) return;
    keysDialog.hidden = !open;
    const toggle = document.querySelector('[data-toggle-keys]');
    if (toggle) toggle.setAttribute('aria-expanded', String(open));
  }
  document.querySelector('[data-toggle-keys]')?.addEventListener('click', () => {
    setKeys(Boolean(keysDialog?.hidden));
  });
  document.querySelector('[data-close-keys]')?.addEventListener('click', () => setKeys(false));
  keysDialog?.addEventListener('click', (e) => {
    if (e.target === keysDialog) setKeys(false);
  });

  // Keyboard navigation.
  document.addEventListener('keydown', (e) => {
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    const tag = document.activeElement?.tagName;
    if (tag === 'INPUT' || tag === 'TEXTAREA') return;

    if (e.key === 'Escape') {
      setKeys(false);
      setDrawer(false);
      return;
    }

    if (e.key === '?') {
      e.preventDefault();
      setKeys(Boolean(keysDialog?.hidden));
      return;
    }

    if (!keysDialog?.hidden) return;

    if (e.key === 'r' || e.key === 'R') {
      e.preventDefault();
      state.mode = state.mode === 'reading' ? 'interactive' : 'reading';
      saveState(state);
      applyReadingMode();
      return;
    }

    if (e.key === '[' && body.dataset.prevHref) {
      e.preventDefault();
      window.location.href = body.dataset.prevHref;
      return;
    }

    if (e.key === ']' && body.dataset.nextHref) {
      e.preventDefault();
      window.location.href = body.dataset.nextHref;
      return;
    }

    if (!chapterSlug || frames.length === 0) return;

    if (e.key >= '1' && e.key <= '4' && state.mode !== 'reading') {
      const targetFrame =
        frames[activeIndex] && !frames[activeIndex].classList.contains('is-answered')
          ? frames[activeIndex]
          : frames.find((f) => !f.classList.contains('is-locked') && !f.classList.contains('is-answered'));
      if (!targetFrame) return;
      const btn = targetFrame.querySelector(`.choice[data-key="${e.key}"]`);
      if (btn) {
        e.preventDefault();
        pickChoice(targetFrame, btn);
      }
      return;
    }

    if (e.key === 'j' || e.key === 'ArrowDown') {
      e.preventDefault();
      focusFrame(activeIndex + 1);
      return;
    }

    if (e.key === 'k' || e.key === 'ArrowUp') {
      e.preventDefault();
      focusFrame(activeIndex - 1);
    }
  });

  // Initial synchronous hydration.
  applyReadingMode();
  if (chapterSlug) {
    const done = doneSetFor(chapterSlug);
    const firstUnanswered = frames.findIndex((f) => !done.has(f.dataset.frameId));
    activeIndex = firstUnanswered === -1 ? Math.max(frames.length - 1, 0) : firstUnanswered;
    renderChapter();
  }
  updateTocAndCover();
})();
