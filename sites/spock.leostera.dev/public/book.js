// Quiet interactive progression, keyboard shortcuts, reading mode, and localStorage persistence
// for *The Little Checker*. Zero dependencies, strict-CSP safe.
(() => {
  const STORAGE_KEY = 'spock:little-checker:v1';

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
      // Ignore storage errors in private browsing.
    }
  }

  const state = loadState();
  const body = document.body;
  const chapterSlug = body.dataset.chapter || null;
  const frames = [...document.querySelectorAll('.qa.frame')];
  const revealables = [...document.querySelectorAll('.revealable')];
  const modeBtn = document.querySelector('[data-toggle-mode]');
  const resetBtn = document.querySelector('[data-reset-chapter]');
  const resetSep = document.querySelector('.reset-sep');
  const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  let activeIndex = 0;

  function doneSetFor(slug) {
    const arr = state.done[slug];
    return new Set(Array.isArray(arr) ? arr : []);
  }

  function applyReadingMode() {
    const reading = state.mode === 'reading';
    body.classList.toggle('reading-mode', reading);
    if (modeBtn) {
      modeBtn.setAttribute('aria-pressed', String(reading));
      modeBtn.textContent = reading ? 'interactive mode' : 'reveal all';
    }
  }

  function renderChapter() {
    if (!chapterSlug) return;
    const done = doneSetFor(chapterSlug);
    const total = frames.length;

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

    revealables.forEach((el) => {
      const after = Number(el.dataset.afterQa ?? -1);
      const unlocked =
        after < 0 ||
        (frames[after] && done.has(frames[after].dataset.frameId)) ||
        after < highestUnlocked;
      el.classList.toggle('is-locked', !unlocked);
    });

    const hasProgress = frames.some((f) => done.has(f.dataset.frameId));
    if (resetBtn) resetBtn.hidden = !hasProgress;
    if (resetSep) resetSep.hidden = !hasProgress;
  }

  function focusFrame(idx) {
    if (idx < 0 || idx >= frames.length) return;
    if (frames[idx].classList.contains('is-locked') && state.mode !== 'reading') return;
    activeIndex = idx;
    renderChapter();
    frames[idx].scrollIntoView({ behavior: reducedMotion ? 'auto' : 'smooth', block: 'center' });
  }

  function renderHint(el, raw) {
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
      activeIndex = Math.min(idx + 1, frames.length - 1);
      renderChapter();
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
      renderHint(hintEl, btn.dataset.hint || 'Not quite — try another answer.');
    }
  }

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

  modeBtn?.addEventListener('click', () => {
    state.mode = state.mode === 'reading' ? 'interactive' : 'reading';
    saveState(state);
    applyReadingMode();
  });

  if (resetBtn && chapterSlug) {
    resetBtn.addEventListener('click', () => {
      if (!window.confirm('Start this chapter over?')) return;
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
      frames[0]?.scrollIntoView({ behavior: reducedMotion ? 'auto' : 'smooth', block: 'center' });
    });
  }

  document.addEventListener('keydown', (e) => {
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    const tag = document.activeElement?.tagName;
    if (tag === 'INPUT' || tag === 'TEXTAREA') return;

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

  applyReadingMode();
  if (chapterSlug) {
    const done = doneSetFor(chapterSlug);
    const firstUnanswered = frames.findIndex((f) => !done.has(f.dataset.frameId));
    activeIndex = firstUnanswered === -1 ? Math.max(frames.length - 1, 0) : firstUnanswered;
    renderChapter();
  }
})();
