(() => {
  const N = 15;
  const PAD = 38;
  const CELL = (560 - 2 * PAD) / (N - 1); // 484 / 14
  const COLS = 'ABCDEFGHIJKLMNO';
  const STAR_POINTS = [
    [3, 3], [3, 7], [3, 11],
    [7, 3], [7, 7], [7, 11],
    [11, 3], [11, 7], [11, 11],
  ];
  const LEVEL_BUDGET_MS = {
    casual: 1200,
    strong: 3500,
    master: 8500,
    max: 18000,
  };
  const PREFS_KEY = 'gomoku_arena_prefs_v1';
  const SCORE_KEY = 'gomoku_arena_score_v1';
  const VALID_THEMES = new Set(['wood', 'hanji', 'celadon', 'ink']);
  const VALID_LEVELS = new Set(['casual', 'strong', 'master', 'max']);

  // ---------- DOM refs ----------
  const rootEl = document.documentElement;
  const svg = document.getElementById('boardSvg');
  const evalRail = document.getElementById('evalRail');
  const evalBar = document.getElementById('evalBar');
  const evalScoreText = document.getElementById('evalScoreText');
  const turnDot = document.getElementById('turnDot');
  const statusText = document.getElementById('statusText');
  const timerText = document.getElementById('timerText');
  const scoreHumanEl = document.getElementById('scoreHuman');
  const scoreAiEl = document.getElementById('scoreAi');
  const scoreDrawWrap = document.getElementById('scoreDrawWrap');
  const scoreDrawEl = document.getElementById('scoreDraw');
  const btnResetScore = document.getElementById('btnResetScore');
  const thinkingRow = document.getElementById('thinkingRow');
  const thinkElapsed = document.getElementById('thinkElapsed');
  const thinkProgressWrap = document.getElementById('thinkProgressWrap');
  const thinkProgressFill = document.getElementById('thinkProgressFill');
  const errorBanner = document.getElementById('errorBanner');
  const errorDetail = document.getElementById('errorDetail');
  const btnRetryAi = document.getElementById('btnRetryAi');
  const btnUndo = document.getElementById('btnUndo');
  const btnNewGame = document.getElementById('btnNewGame');
  const btnNumbers = document.getElementById('btnNumbers');
  const btnSound = document.getElementById('btnSound');
  const soundIcon = document.getElementById('soundIcon');
  const soundLabel = document.getElementById('soundLabel');
  const btnShortcuts = document.getElementById('btnShortcuts');
  const chkTapConfirm = document.getElementById('chkTapConfirm');
  const engineBadge = document.getElementById('engineBadge');
  const statDepth = document.getElementById('statDepth');
  const statNodes = document.getElementById('statNodes');
  const statTime = document.getElementById('statTime');
  const statReason = document.getElementById('statReason');
  const kifuList = document.getElementById('kifuList');
  const moveCountLabel = document.getElementById('moveCountLabel');
  const btnCopyKifu = document.getElementById('btnCopyKifu');
  const btnNavFirst = document.getElementById('btnNavFirst');
  const btnNavPrev = document.getElementById('btnNavPrev');
  const btnNavNext = document.getElementById('btnNavNext');
  const btnNavLast = document.getElementById('btnNavLast');
  const reviewBar = document.getElementById('reviewBar');
  const reviewText = document.getElementById('reviewText');
  const btnReturnLive = document.getElementById('btnReturnLive');
  const touchConfirmBar = document.getElementById('touchConfirmBar');
  const pendingCoord = document.getElementById('pendingCoord');
  const btnCancelPending = document.getElementById('btnCancelPending');
  const btnConfirmPending = document.getElementById('btnConfirmPending');
  const postGameBar = document.getElementById('postGameBar');
  const postGameText = document.getElementById('postGameText');
  const btnPostRematch = document.getElementById('btnPostRematch');
  const winOverlay = document.getElementById('winOverlay');
  const winBadge = document.getElementById('winBadge');
  const winTitle = document.getElementById('winTitle');
  const winSub = document.getElementById('winSub');
  const btnOverlayRematch = document.getElementById('btnOverlayRematch');
  const btnOverlayView = document.getElementById('btnOverlayView');
  const confirmModal = document.getElementById('confirmModal');
  const btnConfirmCancel = document.getElementById('btnConfirmCancel');
  const btnConfirmOk = document.getElementById('btnConfirmOk');
  const shortcutsModal = document.getElementById('shortcutsModal');
  const btnCloseShortcuts = document.getElementById('btnCloseShortcuts');
  const toastEl = document.getElementById('toast');

  // ---------- Persistence ----------
  const isCoarsePointer = Boolean(window.matchMedia && window.matchMedia('(pointer: coarse)').matches);

  function loadPrefs() {
    const defaults = {
      theme: 'wood',
      showNumbers: false,
      soundOn: true,
      level: 'master',
      side: 0,
      tapConfirm: isCoarsePointer,
    };
    try {
      const saved = JSON.parse(localStorage.getItem(PREFS_KEY) || '{}');
      return {
        theme: VALID_THEMES.has(saved.theme) ? saved.theme : defaults.theme,
        showNumbers: typeof saved.showNumbers === 'boolean' ? saved.showNumbers : defaults.showNumbers,
        soundOn: typeof saved.soundOn === 'boolean' ? saved.soundOn : defaults.soundOn,
        level: VALID_LEVELS.has(saved.level) ? saved.level : defaults.level,
        side: saved.side === 1 ? 1 : 0,
        tapConfirm: typeof saved.tapConfirm === 'boolean' ? saved.tapConfirm : defaults.tapConfirm,
      };
    } catch (_) {
      return defaults;
    }
  }

  function savePrefs() {
    try {
      localStorage.setItem(PREFS_KEY, JSON.stringify(prefs));
    } catch (_) {}
  }

  function loadScore() {
    try {
      const s = JSON.parse(localStorage.getItem(SCORE_KEY) || '{}');
      return {
        human: Number.isInteger(s.human) && s.human >= 0 ? s.human : 0,
        ai: Number.isInteger(s.ai) && s.ai >= 0 ? s.ai : 0,
        draw: Number.isInteger(s.draw) && s.draw >= 0 ? s.draw : 0,
      };
    } catch (_) {
      return { human: 0, ai: 0, draw: 0 };
    }
  }

  function saveScore() {
    try {
      localStorage.setItem(SCORE_KEY, JSON.stringify(sessionScore));
    } catch (_) {}
  }

  // ---------- State ----------
  const prefs = loadPrefs();
  const sessionScore = loadScore();

  let board = Array.from({ length: N }, () => Array(N).fill(-1));
  let moves = []; // { row, col, side, telemetry? }
  let humanSide = prefs.side;
  let level = prefs.level;
  let turn = 0; // 0=Black, 1=White
  let gameOver = false;
  let winLine = []; // [[r,c], ...]
  let winnerSide = null; // 0 | 1 | null
  let recordedOutcome = null; // 'human' | 'ai' | 'draw' | null
  let aiThinking = false;
  let aiThinkStart = 0;
  let aiThinkBudgetMs = LEVEL_BUDGET_MS[level];
  let aiThinkInterval = null;
  let lastAiError = null;
  let viewIndex = null; // null = live, else 0..moves.length
  let hoveredMoveIdx = null;
  let pendingCell = null; // { row, col } | null
  let kbCursor = { row: 7, col: 7 };
  let kbActive = false;
  let startTs = null;
  let timerId = null;
  let requestSeq = 0;
  let audioCtx = null;
  let toastTimer = null;
  let confirmAction = null;
  let lastFocusBeforeModal = null;
  let hoverCoord = null; // { row, col } | null
  let copyResetTimer = null;
  let hitCells = []; // 15x15 cache of SVG hit circles

  // ---------- Helpers ----------
  function coordStr(r, c) {
    return `${COLS[c]}${N - r}`;
  }

  function posX(c) {
    return PAD + c * CELL;
  }

  function posY(r) {
    return PAD + r * CELL;
  }

  function svgEl(tag, attrs = {}) {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, String(v));
    return el;
  }

  function shownMoveCount() {
    return viewIndex === null ? moves.length : Math.max(0, Math.min(viewIndex, moves.length));
  }

  function isLiveView() {
    return viewIndex === null || viewIndex === moves.length;
  }

  function showToast(message) {
    toastEl.textContent = message;
    toastEl.classList.remove('hidden');
    if (toastTimer) clearTimeout(toastTimer);
    toastTimer = setTimeout(() => {
      toastEl.classList.add('hidden');
    }, 2200);
  }

  // ---------- Audio ----------
  function ensureAudioCtx() {
    if (!audioCtx) {
      const Ctx = window.AudioContext || window.webkitAudioContext;
      if (Ctx) audioCtx = new Ctx();
    }
    if (audioCtx && audioCtx.state === 'suspended') {
      audioCtx.resume().catch(() => {});
    }
    return audioCtx;
  }

  function playStoneSound() {
    if (!prefs.soundOn) return;
    try {
      const ctx = ensureAudioCtx();
      if (!ctx) return;
      const now = ctx.currentTime;
      const jitter = 0.95 + Math.random() * 0.1;

      // Crisp wooden click via short filtered noise burst
      const bufSize = Math.floor(ctx.sampleRate * 0.018);
      const buffer = ctx.createBuffer(1, bufSize, ctx.sampleRate);
      const data = buffer.getChannelData(0);
      for (let i = 0; i < bufSize; i++) {
        data[i] = (Math.random() * 2 - 1) * Math.exp(-i / (bufSize * 0.28));
      }
      const noise = ctx.createBufferSource();
      noise.buffer = buffer;

      const filter = ctx.createBiquadFilter();
      filter.type = 'bandpass';
      filter.frequency.setValueAtTime(1650 * jitter, now);
      filter.Q.setValueAtTime(1.8, now);

      const nGain = ctx.createGain();
      nGain.gain.setValueAtTime(0.16, now);
      nGain.gain.exponentialRampToValueAtTime(0.001, now + 0.02);

      noise.connect(filter);
      filter.connect(nGain);
      nGain.connect(ctx.destination);
      noise.start(now);

      // Warm low body thud
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = 'triangle';
      osc.frequency.setValueAtTime(215 * jitter, now);
      osc.frequency.exponentialRampToValueAtTime(78 * jitter, now + 0.048);

      gain.gain.setValueAtTime(0.17, now);
      gain.gain.exponentialRampToValueAtTime(0.001, now + 0.055);

      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start(now);
      osc.stop(now + 0.06);
    } catch (_) {}
  }

  function playWinSound(humanWon) {
    if (!prefs.soundOn) return;
    try {
      const ctx = ensureAudioCtx();
      if (!ctx) return;
      const now = ctx.currentTime;
      const notes = humanWon ? [392, 493.88, 587.33] : [329.63, 277.18, 220];
      notes.forEach((freq, idx) => {
        const osc = ctx.createOscillator();
        const gain = ctx.createGain();
        const t = now + idx * 0.085;
        osc.type = 'triangle';
        osc.frequency.setValueAtTime(freq, t);
        gain.gain.setValueAtTime(0.001, t);
        gain.gain.linearRampToValueAtTime(0.11, t + 0.02);
        gain.gain.exponentialRampToValueAtTime(0.001, t + 0.28);
        osc.connect(gain);
        gain.connect(ctx.destination);
        osc.start(t);
        osc.stop(t + 0.3);
      });
    } catch (_) {}
  }

  // ---------- Game Logic ----------
  function checkWinner(r, c, side) {
    const dirs = [[0, 1], [1, 0], [1, 1], [1, -1]];
    const seen = new Set();
    const allWinning = [];

    for (const [dr, dc] of dirs) {
      const line = [[r, c]];
      for (const sgn of [-1, 1]) {
        let nr = r + dr * sgn;
        let nc = c + dc * sgn;
        while (nr >= 0 && nr < N && nc >= 0 && nc < N && board[nr][nc] === side) {
          line.push([nr, nc]);
          nr += dr * sgn;
          nc += dc * sgn;
        }
      }
      if (line.length >= 5) {
        for (const cell of line) {
          const key = `${cell[0]},${cell[1]}`;
          if (!seen.has(key)) {
            seen.add(key);
            allWinning.push(cell);
          }
        }
      }
    }
    return allWinning.length >= 5 ? allWinning : null;
  }

  function startTimer() {
    if (timerId) clearInterval(timerId);
    startTs = Date.now();
    timerText.textContent = '0:00';
    timerId = setInterval(() => {
      if (!startTs || gameOver) return;
      const sec = Math.floor((Date.now() - startTs) / 1000);
      const m = Math.floor(sec / 60);
      const s = sec % 60;
      timerText.textContent = `${m}:${s < 10 ? '0' : ''}${s}`;
    }, 500);
  }

  function stopThinkingTimer() {
    if (aiThinkInterval) {
      clearInterval(aiThinkInterval);
      aiThinkInterval = null;
    }
    thinkingRow.classList.add('hidden');
    thinkProgressFill.style.width = '0%';
    thinkProgressWrap.setAttribute('aria-valuenow', '0');
  }

  function startThinkingTimer() {
    stopThinkingTimer();
    aiThinkStart = Date.now();
    aiThinkBudgetMs = LEVEL_BUDGET_MS[level] || 8500;
    const budgetSec = (aiThinkBudgetMs / 1000).toFixed(1);
    thinkingRow.classList.remove('hidden');
    thinkElapsed.textContent = `0.0s / ~${budgetSec}s`;

    aiThinkInterval = setInterval(() => {
      if (!aiThinking) {
        stopThinkingTimer();
        return;
      }
      const elapsed = Date.now() - aiThinkStart;
      const pct = Math.min(95, Math.round((elapsed / aiThinkBudgetMs) * 100));
      thinkElapsed.textContent = `${(elapsed / 1000).toFixed(1)}s / ~${budgetSec}s`;
      thinkProgressFill.style.width = `${pct}%`;
      thinkProgressWrap.setAttribute('aria-valuenow', String(pct));
    }, 100);
  }

  // ---------- UI Sync ----------
  function renderSoundButton() {
    btnSound.classList.toggle('active', prefs.soundOn);
    btnSound.setAttribute('aria-pressed', String(prefs.soundOn));
    soundLabel.textContent = prefs.soundOn ? 'Âm thanh' : 'Tắt tiếng';
    soundIcon.innerHTML = prefs.soundOn
      ? `<svg viewBox="0 0 18 18" width="15" height="15" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round">
           <path d="M3 7h3l4-3.2v10.4L6 11H3z" />
           <path d="M12.7 6.3a4 4 0 0 1 0 5.4" />
           <path d="M14.8 4.4a6.7 6.7 0 0 1 0 9.2" />
         </svg>`
      : `<svg viewBox="0 0 18 18" width="15" height="15" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round">
           <path d="M3 7h3l4-3.2v10.4L6 11H3z" />
           <path d="M12.6 6.8l3.4 4.4" />
           <path d="M16 6.8l-3.4 4.4" />
         </svg>`;
  }

  function applyTheme(themeName) {
    const safe = VALID_THEMES.has(themeName) ? themeName : 'wood';
    prefs.theme = safe;
    rootEl.dataset.theme = safe;
    document.querySelectorAll('.swatch[data-theme]').forEach((btn) => {
      const active = btn.dataset.theme === safe;
      btn.classList.toggle('active', active);
      btn.setAttribute('aria-checked', String(active));
    });
    savePrefs();
  }

  function syncSegmentedControls() {
    document.querySelectorAll('.seg-btn[data-side]').forEach((btn) => {
      const active = Number(btn.dataset.side) === humanSide;
      btn.classList.toggle('active', active);
      btn.setAttribute('aria-checked', String(active));
    });
    document.querySelectorAll('.seg-btn[data-level]').forEach((btn) => {
      const active = btn.dataset.level === level;
      btn.classList.toggle('active', active);
      btn.setAttribute('aria-checked', String(active));
    });
  }

  function renderSessionScore() {
    scoreHumanEl.textContent = String(sessionScore.human);
    scoreAiEl.textContent = String(sessionScore.ai);
    scoreDrawEl.textContent = String(sessionScore.draw);
    scoreDrawWrap.classList.toggle('hidden', sessionScore.draw === 0);
  }

  function renderNumbersButton() {
    btnNumbers.classList.toggle('active', prefs.showNumbers);
    btnNumbers.setAttribute('aria-pressed', String(prefs.showNumbers));
  }

  // ---------- Board SVG ----------
  function buildBoardBase() {
    svg.innerHTML = '';
    hitCells = Array.from({ length: N }, () => Array(N).fill(null));

    const defs = svgEl('defs');
    defs.innerHTML = `
      <radialGradient id="gradBlack" cx="32%" cy="28%" r="72%">
        <stop offset="0%" style="stop-color: var(--black-stone-hi)" />
        <stop offset="48%" style="stop-color: var(--black-stone-mid)" />
        <stop offset="100%" style="stop-color: var(--black-stone-lo)" />
      </radialGradient>
      <radialGradient id="gradWhite" cx="32%" cy="28%" r="74%">
        <stop offset="0%" style="stop-color: var(--white-stone-hi)" />
        <stop offset="68%" style="stop-color: var(--white-stone-mid)" />
        <stop offset="100%" style="stop-color: var(--white-stone-lo)" />
      </radialGradient>
      <filter id="stoneShadow" x="-26%" y="-26%" width="152%" height="152%">
        <feDropShadow dx="1.1" dy="2.1" stdDeviation="1.7" flood-color="#000000" flood-opacity="0.34" />
      </filter>
    `;
    svg.appendChild(defs);

    const gridGroup = svgEl('g', { id: 'gridLayer' });
    for (let i = 0; i < N; i++) {
      const p = posX(i);
      const isEdge = i === 0 || i === N - 1;
      gridGroup.appendChild(svgEl('line', {
        x1: posX(0), y1: p, x2: posX(N - 1), y2: p,
        stroke: 'var(--grid-color)',
        'stroke-width': isEdge ? 1.65 : 1,
      }));
      gridGroup.appendChild(svgEl('line', {
        x1: p, y1: posY(0), x2: p, y2: posY(N - 1),
        stroke: 'var(--grid-color)',
        'stroke-width': isEdge ? 1.65 : 1,
      }));

      const colTop = svgEl('text', {
        x: p, y: 17, 'text-anchor': 'middle', class: 'coord-label', 'data-col': i,
      });
      colTop.textContent = COLS[i];
      gridGroup.appendChild(colTop);

      const colBot = svgEl('text', {
        x: p, y: 551, 'text-anchor': 'middle', class: 'coord-label', 'data-col': i,
      });
      colBot.textContent = COLS[i];
      gridGroup.appendChild(colBot);

      const rowL = svgEl('text', {
        x: 15, y: p + 3.8, 'text-anchor': 'middle', class: 'coord-label', 'data-row': i,
      });
      rowL.textContent = String(N - i);
      gridGroup.appendChild(rowL);

      const rowR = svgEl('text', {
        x: 545, y: p + 3.8, 'text-anchor': 'middle', class: 'coord-label', 'data-row': i,
      });
      rowR.textContent = String(N - i);
      gridGroup.appendChild(rowR);
    }

    for (const [sr, sc] of STAR_POINTS) {
      gridGroup.appendChild(svgEl('circle', {
        cx: posX(sc), cy: posY(sr), r: 3.3, fill: 'var(--grid-color)',
      }));
    }
    svg.appendChild(gridGroup);

    svg.appendChild(svgEl('circle', {
      id: 'ghostStone', class: 'ghost-stone', cx: 0, cy: 0, r: 14.3,
    }));
    svg.appendChild(svgEl('g', { id: 'kbCursorLayer' }));
    svg.appendChild(svgEl('g', { id: 'pendingLayer' }));
    svg.appendChild(svgEl('g', { id: 'stonesLayer' }));
    svg.appendChild(svgEl('g', { id: 'highlightLayer' }));

    const hitLayer = svgEl('g', { id: 'hitLayer' });
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        const hit = svgEl('circle', {
          class: 'board-hit',
          cx: posX(c),
          cy: posY(r),
          r: CELL * 0.49,
          'data-r': r,
          'data-c': c,
        });
        hit.addEventListener('pointerenter', (e) => {
          if (e.pointerType === 'mouse') onHover(r, c);
        });
        hit.addEventListener('pointerleave', (e) => {
          if (e.pointerType === 'mouse') hideHover();
        });
        hit.addEventListener('click', () => onCellClick(r, c));
        hitLayer.appendChild(hit);
        hitCells[r][c] = hit;
      }
    }
    svg.appendChild(hitLayer);
  }

  function updateCoordHighlight(coord) {
    hoverCoord = coord;
    svg.querySelectorAll('.coord-label.active').forEach((el) => el.classList.remove('active'));
    if (!coord) return;
    svg.querySelectorAll(`.coord-label[data-row="${coord.row}"], .coord-label[data-col="${coord.col}"]`).forEach((el) => {
      el.classList.add('active');
    });
  }

  function isBoardPlayable() {
    return !gameOver && !aiThinking && turn === humanSide && isLiveView();
  }

  function onHover(r, c) {
    updateCoordHighlight({ row: r, col: c });
    const ghost = document.getElementById('ghostStone');
    if (!ghost || !isBoardPlayable() || board[r][c] !== -1) {
      if (ghost) ghost.style.opacity = '0';
      return;
    }
    ghost.setAttribute('cx', posX(c));
    ghost.setAttribute('cy', posY(r));
    ghost.setAttribute('fill', humanSide === 0 ? 'rgba(26, 30, 28, 0.44)' : 'rgba(255, 253, 248, 0.72)');
    ghost.setAttribute('stroke', humanSide === 0 ? 'rgba(255,255,255,0.22)' : 'rgba(70,60,50,0.45)');
    ghost.setAttribute('stroke-width', '1');
    ghost.style.opacity = '1';
  }

  function hideHover() {
    const ghost = document.getElementById('ghostStone');
    if (ghost) ghost.style.opacity = '0';
    updateCoordHighlight(kbActive ? kbCursor : null);
  }

  function renderKbCursor() {
    const layer = document.getElementById('kbCursorLayer');
    if (!layer) return;
    layer.innerHTML = '';
    if (!kbActive || !isBoardPlayable()) return;
    layer.appendChild(svgEl('rect', {
      x: posX(kbCursor.col) - 16,
      y: posY(kbCursor.row) - 16,
      width: 32,
      height: 32,
      rx: 6,
      class: 'kb-cursor',
    }));
  }

  function renderPendingCell() {
    const layer = document.getElementById('pendingLayer');
    if (!layer) return;
    layer.innerHTML = '';
    if (!pendingCell || !isBoardPlayable() || board[pendingCell.row][pendingCell.col] !== -1) {
      touchConfirmBar.classList.add('hidden');
      return;
    }
    const cx = posX(pendingCell.col);
    const cy = posY(pendingCell.row);
    layer.appendChild(svgEl('circle', {
      cx, cy, r: 14,
      fill: humanSide === 0 ? 'rgba(28, 32, 30, 0.5)' : 'rgba(255, 252, 246, 0.78)',
      stroke: humanSide === 0 ? 'var(--black-stone-stroke)' : 'var(--white-stone-stroke)',
      'stroke-width': 1,
    }));
    layer.appendChild(svgEl('circle', {
      cx, cy, r: 16.5, class: 'pending-ring',
    }));
    pendingCoord.textContent = coordStr(pendingCell.row, pendingCell.col);
    touchConfirmBar.classList.remove('hidden');
  }

  function renderHoverHighlight() {
    const layer = document.getElementById('highlightLayer');
    if (!layer) return;
    layer.innerHTML = '';
    const count = shownMoveCount();
    if (hoveredMoveIdx === null || hoveredMoveIdx < 0 || hoveredMoveIdx >= count) return;
    const m = moves[hoveredMoveIdx];
    layer.appendChild(svgEl('circle', {
      cx: posX(m.col),
      cy: posY(m.row),
      r: 17.5,
      class: 'kifu-hover-ring',
    }));
  }

  function syncBoardCursorStates() {
    const live = isLiveView();
    const occupiedSet = new Set();
    const count = shownMoveCount();
    for (let i = 0; i < count; i++) {
      occupiedSet.add(`${moves[i].row},${moves[i].col}`);
    }

    svg.classList.toggle('thinking', aiThinking && live);
    svg.classList.toggle('locked', !aiThinking && !isBoardPlayable());

    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        const hit = hitCells[r] && hitCells[r][c];
        if (hit) {
          hit.classList.toggle('occupied', occupiedSet.has(`${r},${c}`));
        }
      }
    }
  }

  function renderStones(animateIdx = -1) {
    const layer = document.getElementById('stonesLayer');
    if (!layer) return;
    layer.innerHTML = '';

    const count = shownMoveCount();
    const showWin = gameOver && count === moves.length && winLine.length >= 5;
    const winSet = showWin ? new Set(winLine.map(([r, c]) => `${r},${c}`)) : new Set();

    for (let i = 0; i < count; i++) {
      const m = moves[i];
      const cx = posX(m.col);
      const cy = posY(m.row);
      const isBlack = m.side === 0;
      const isLast = i === count - 1;
      const g = svgEl('g');

      if (i === animateIdx && isLiveView()) {
        g.classList.add('stone-new');
      }

      g.appendChild(svgEl('circle', {
        cx, cy, r: 14.5,
        fill: isBlack ? 'url(#gradBlack)' : 'url(#gradWhite)',
        stroke: isBlack ? 'var(--black-stone-stroke)' : 'var(--white-stone-stroke)',
        'stroke-width': isBlack ? 1.05 : 1.1,
        filter: 'url(#stoneShadow)',
      }));

      if (winSet.has(`${m.row},${m.col}`)) {
        g.appendChild(svgEl('circle', {
          cx, cy, r: 16.1, class: 'win-ring',
        }));
      }

      if (prefs.showNumbers) {
        if (isLast && !winSet.has(`${m.row},${m.col}`)) {
          g.appendChild(svgEl('circle', {
            cx, cy, r: 14.9,
            class: 'last-move-ring',
            stroke: isBlack ? 'var(--last-ring-on-black)' : 'var(--last-ring-on-white)',
          }));
        }
        const txt = svgEl('text', {
          x: cx,
          y: cy + 3.8,
          'text-anchor': 'middle',
          'font-family': "'JetBrains Mono', ui-monospace, monospace",
          'font-size': i >= 99 ? 9.2 : 10.6,
          'font-weight': isLast ? 700 : 600,
          fill: isLast
            ? (isBlack ? 'var(--last-num-on-black)' : 'var(--last-num-on-white)')
            : (isBlack ? '#F4F1EA' : '#211C16'),
        });
        txt.textContent = String(i + 1);
        g.appendChild(txt);
      } else if (isLast) {
        g.appendChild(svgEl('circle', {
          cx, cy, r: 4.1,
          fill: isBlack ? 'var(--last-ring-on-black)' : 'var(--last-ring-on-white)',
        }));
      }

      layer.appendChild(g);
    }

    syncBoardCursorStates();
    renderKbCursor();
    renderPendingCell();
    renderHoverHighlight();
  }

  // ---------- Eval & Telemetry ----------
  function findLatestTelemetryUpTo(count) {
    for (let i = count - 1; i >= 0; i--) {
      if (moves[i] && moves[i].telemetry) return moves[i].telemetry;
    }
    return null;
  }

  function renderTelemetry(telemetry) {
    if (!telemetry) {
      evalBar.style.setProperty('--black-pct', '50%');
      evalRail.setAttribute('aria-label', 'Thanh đánh giá thế cờ: cân bằng');
      evalScoreText.textContent = 'Cân bằng (0)';
      statDepth.textContent = '—';
      statNodes.textContent = '—';
      statTime.textContent = '—';
      statReason.textContent = '—';
      if (!aiThinking && !lastAiError) {
        engineBadge.className = 'badge';
        engineBadge.textContent = 'Sẵn sàng';
      }
      return;
    }

    const blackScore = telemetry.aiSide === 0 ? telemetry.score : -telemetry.score;
    const isWin = Math.abs(blackScore) >= 900000;
    let pct = 50;

    if (isWin) {
      pct = blackScore > 0 ? 97 : 3;
      const text = blackScore > 0 ? 'Đen thắng cưỡng bức!' : 'Trắng thắng cưỡng bức!';
      evalScoreText.textContent = text;
      evalRail.setAttribute('aria-label', `Thanh đánh giá thế cờ: ${text}`);
    } else {
      pct = Math.round(100 / (1 + Math.exp(-blackScore / 1800)));
      pct = Math.max(6, Math.min(94, pct));
      const sign = blackScore > 0 ? '+' : '';
      const label = blackScore > 300 ? 'Đen ưu' : (blackScore < -300 ? 'Trắng ưu' : 'Cân bằng');
      const text = `${label} (${sign}${blackScore})`;
      evalScoreText.textContent = text;
      evalRail.setAttribute('aria-label', `Thanh đánh giá thế cờ: ${text}`);
    }

    evalBar.style.setProperty('--black-pct', `${pct}%`);
    statDepth.textContent = telemetry.depth != null ? `${telemetry.depth}` : '—';
    statNodes.textContent = telemetry.nodes != null
      ? telemetry.nodes.toLocaleString('vi-VN')
      : (telemetry.dfpn ? `${telemetry.dfpn.nodes.toLocaleString('vi-VN')} df-pn` : '—');
    statTime.textContent = telemetry.elapsedMs != null ? `${(telemetry.elapsedMs / 1000).toFixed(2)}s` : '—';
    statReason.textContent = telemetry.reason || '—';

    if (!aiThinking && !lastAiError) {
      const reason = telemetry.reason || '';
      const isVct = reason.includes('VCT') || reason.includes('VCF') || reason === 'FIVE';
      const isBook = reason === 'BOOK';
      engineBadge.className = 'badge' + (isVct ? ' vct' : (isBook ? ' book' : ''));
      engineBadge.textContent = isVct ? 'Sát chiêu!' : (isBook ? 'Khai cuộc' : 'Gomoku v1');
    }
  }

  // ---------- Kifu Rendering & Review ----------
  function renderSubbars() {
    const count = shownMoveCount();
    const reviewing = !isLiveView();

    if (reviewing) {
      reviewBar.classList.remove('hidden');
      reviewText.textContent = `Đang xem nước ${count} / ${moves.length}`;
    } else {
      reviewBar.classList.add('hidden');
    }

    if (gameOver && winOverlay.classList.contains('hidden') && !reviewing) {
      postGameBar.classList.remove('hidden');
      if (winnerSide === null) {
        postGameText.textContent = 'Ván đấu hòa.';
      } else {
        postGameText.textContent = winnerSide === humanSide
          ? `Bạn đã thắng sau ${moves.length} nước.`
          : `Antigravity AI thắng sau ${moves.length} nước.`;
      }
    } else {
      postGameBar.classList.add('hidden');
    }
  }

  function renderKifu() {
    const count = shownMoveCount();
    moveCountLabel.textContent = `${moves.length} nước`;
    btnCopyKifu.disabled = moves.length === 0;

    btnNavFirst.disabled = moves.length === 0 || count === 0;
    btnNavPrev.disabled = moves.length === 0 || count === 0;
    btnNavNext.disabled = moves.length === 0 || count === moves.length;
    btnNavLast.disabled = moves.length === 0 || count === moves.length;

    if (moves.length === 0) {
      kifuList.innerHTML = '<div class="empty-history">Chọn một giao điểm trên bàn cờ để bắt đầu ván mới.</div>';
      return;
    }

    const frag = document.createDocumentFragment();
    for (let i = 0; i < moves.length; i += 2) {
      const row = document.createElement('div');
      row.className = 'kifu-row';

      const turnCell = document.createElement('span');
      turnCell.className = 'kifu-turn mono';
      turnCell.textContent = `${Math.floor(i / 2) + 1}.`;
      row.appendChild(turnCell);

      for (const offset of [0, 1]) {
        const idx = i + offset;
        if (idx < moves.length) {
          const m = moves[idx];
          const btn = document.createElement('button');
          btn.type = 'button';
          btn.className = 'kifu-cell mono';
          if (idx === count - 1) btn.classList.add('active');
          if (idx === moves.length - 1) btn.classList.add('latest');
          if (idx >= count) btn.classList.add('future');
          btn.textContent = coordStr(m.row, m.col);
          btn.setAttribute('aria-label', `Nước ${idx + 1}: ${m.side === 0 ? 'Đen' : 'Trắng'} ${coordStr(m.row, m.col)}`);
          btn.addEventListener('click', () => {
            if (idx + 1 === moves.length) {
              setViewIndex(null);
            } else {
              setViewIndex(idx + 1);
            }
          });
          btn.addEventListener('mouseenter', () => {
            hoveredMoveIdx = idx;
            renderHoverHighlight();
          });
          btn.addEventListener('mouseleave', () => {
            if (hoveredMoveIdx === idx) {
              hoveredMoveIdx = null;
              renderHoverHighlight();
            }
          });
          row.appendChild(btn);
        } else {
          const empty = document.createElement('span');
          empty.className = 'kifu-cell-empty';
          empty.textContent = '—';
          row.appendChild(empty);
        }
      }
      frag.appendChild(row);
    }

    kifuList.innerHTML = '';
    kifuList.appendChild(frag);

    const activeCell = kifuList.querySelector('.kifu-cell.active');
    if (activeCell) {
      const listRect = kifuList.getBoundingClientRect();
      const cellRect = activeCell.getBoundingClientRect();
      if (cellRect.top < listRect.top) {
        kifuList.scrollTop -= (listRect.top - cellRect.top);
      } else if (cellRect.bottom > listRect.bottom) {
        kifuList.scrollTop += (cellRect.bottom - listRect.bottom);
      }
    }
  }

  function setViewIndex(next) {
    if (next === null || next >= moves.length) {
      viewIndex = null;
    } else {
      viewIndex = Math.max(0, next);
    }
    pendingCell = null;
    renderStones();
    renderKifu();
    renderSubbars();
    renderTelemetry(findLatestTelemetryUpTo(shownMoveCount()));
    updateStatusUI();
  }

  function formatKifuText() {
    const parts = [];
    for (let i = 0; i < moves.length; i += 2) {
      const b = coordStr(moves[i].row, moves[i].col);
      const w = moves[i + 1] ? ` ${coordStr(moves[i + 1].row, moves[i + 1].col)}` : '';
      parts.push(`${Math.floor(i / 2) + 1}. ${b}${w}`);
    }
    return parts.join('  ');
  }

  async function copyKifu() {
    if (moves.length === 0) return;
    const text = formatKifuText();
    let ok = false;
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        await navigator.clipboard.writeText(text);
        ok = true;
      }
    } catch (_) {}
    if (!ok) {
      try {
        const ta = document.createElement('textarea');
        ta.value = text;
        ta.style.position = 'fixed';
        ta.style.opacity = '0';
        document.body.appendChild(ta);
        ta.select();
        ok = document.execCommand('copy');
        document.body.removeChild(ta);
      } catch (_) {}
    }
    if (ok) {
      btnCopyKifu.textContent = 'Đã chép';
      showToast('Đã sao chép kỳ phổ');
      if (copyResetTimer) clearTimeout(copyResetTimer);
      copyResetTimer = setTimeout(() => {
        btnCopyKifu.textContent = 'Sao chép';
      }, 1500);
    } else {
      showToast('Không thể sao chép kỳ phổ');
    }
  }

  // ---------- Status & Modals ----------
  function updateStatusUI() {
    turnDot.className = 'dot ' + (turn === 0 ? 'black' : 'white');

    if (gameOver) {
      if (winnerSide !== null) {
        statusText.textContent = winnerSide === humanSide ? 'Bạn đã thắng!' : 'Antigravity AI thắng!';
      } else {
        statusText.textContent = 'Hòa cờ (kín bàn)!';
      }
    } else if (lastAiError) {
      statusText.textContent = 'Tạm dừng — lỗi kết nối AI';
    } else if (aiThinking) {
      statusText.textContent = 'Antigravity AI đang nghĩ…';
    } else if (!isLiveView()) {
      statusText.textContent = `Đang xem lại (${shownMoveCount()}/${moves.length})`;
    } else if (turn === humanSide) {
      statusText.textContent = `Lượt của bạn (${humanSide === 0 ? 'Đen' : 'Trắng'})`;
    } else {
      statusText.textContent = 'Chờ AI…';
    }

    if (lastAiError) {
      errorBanner.classList.remove('hidden');
      errorDetail.textContent = lastAiError;
      engineBadge.className = 'badge vct';
      engineBadge.textContent = 'Lỗi';
    } else {
      errorBanner.classList.add('hidden');
    }

    const hasHumanMove = moves.some((m) => m.side === humanSide);
    btnUndo.disabled = !hasHumanMove;
  }

  function showWinOverlay(side) {
    const isDraw = side === null;
    if (isDraw) {
      winBadge.className = 'win-badge';
      winBadge.textContent = 'HÒA CỜ';
      winTitle.textContent = 'Ván đấu hòa!';
      winSub.textContent = 'Cả 225 giao điểm đã được lấp đầy.';
    } else {
      const humanWon = side === humanSide;
      winBadge.className = 'win-badge' + (humanWon ? '' : ' lose');
      winBadge.textContent = humanWon ? 'CHIẾN THẮNG' : 'KẾT THÚC';
      winTitle.textContent = humanWon ? 'Bạn thắng!' : 'Antigravity AI thắng!';
      winSub.textContent = `${side === 0 ? 'Quân Đen' : 'Quân Trắng'} hoàn tất 5 quân liên tiếp sau ${moves.length} nước.`;
    }
    winOverlay.classList.remove('hidden');
    renderSubbars();
  }

  function openModal(modalEl, focusTarget) {
    lastFocusBeforeModal = document.activeElement;
    modalEl.classList.remove('hidden');
    if (focusTarget) setTimeout(() => focusTarget.focus({ preventScroll: true }), 0);
  }

  function closeModal(modalEl) {
    modalEl.classList.add('hidden');
    if (lastFocusBeforeModal && typeof lastFocusBeforeModal.focus === 'function') {
      lastFocusBeforeModal.focus({ preventScroll: true });
      lastFocusBeforeModal = null;
    }
  }

  function confirmResetIfNeeded(actionFn) {
    if (moves.length >= 2 && !gameOver) {
      confirmAction = actionFn;
      openModal(confirmModal, btnConfirmCancel);
    } else {
      actionFn();
    }
  }

  // ---------- Move Placement & AI ----------
  function recordOutcome(outcome) {
    if (recordedOutcome !== null) return;
    recordedOutcome = outcome;
    sessionScore[outcome]++;
    saveScore();
    renderSessionScore();
  }

  function revertOutcomeIfNeeded() {
    if (recordedOutcome === null) return;
    if (sessionScore[recordedOutcome] > 0) sessionScore[recordedOutcome]--;
    recordedOutcome = null;
    saveScore();
    renderSessionScore();
  }

  function placeStone(r, c, side, telemetry = null) {
    board[r][c] = side;
    const entry = { row: r, col: c, side };
    if (telemetry) entry.telemetry = telemetry;
    moves.push(entry);
    viewIndex = null;
    pendingCell = null;
    lastAiError = null;

    if (moves.length === 1) startTimer();

    const line = checkWinner(r, c, side);
    if (line) {
      gameOver = true;
      winLine = line;
      winnerSide = side;
      recordOutcome(side === humanSide ? 'human' : 'ai');
      playStoneSound();
      playWinSound(side === humanSide);
      showWinOverlay(side);
    } else if (moves.length >= N * N) {
      gameOver = true;
      winLine = [];
      winnerSide = null;
      recordOutcome('draw');
      playStoneSound();
      showWinOverlay(null);
    } else {
      turn = side ^ 1;
      playStoneSound();
    }

    hideHover();
    renderStones(moves.length - 1);
    renderKifu();
    renderSubbars();
    if (telemetry) renderTelemetry(telemetry);
    updateStatusUI();
  }

  async function requestAiMove() {
    if (gameOver || aiThinking) return;
    const aiSide = humanSide ^ 1;
    if (turn !== aiSide) return;

    const mySeq = ++requestSeq;
    lastAiError = null;
    aiThinking = true;
    engineBadge.className = 'badge busy';
    engineBadge.textContent = 'Đang tính…';
    startThinkingTimer();
    syncBoardCursorStates();
    updateStatusUI();

    const black = [];
    const white = [];
    for (const m of moves) {
      if (m.side === 0) black.push([m.row, m.col]);
      else white.push([m.row, m.col]);
    }

    try {
      const resp = await fetch('/api/move', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ black, white, aiSide, level }),
      });
      if (mySeq !== requestSeq) return;

      const data = await resp.json();
      if (!resp.ok) {
        if (data && data.cancelled) return;
        throw new Error((data && data.error) || `HTTP ${resp.status}`);
      }

      aiThinking = false;
      stopThinkingTimer();

      const telemetry = {
        depth: data.depth,
        nodes: data.nodes,
        elapsedMs: data.elapsedMs,
        reason: data.reason,
        score: data.score || 0,
        aiSide,
        dfpn: data.dfpn || null,
      };

      if (
        Number.isInteger(data.row) && Number.isInteger(data.col) &&
        data.row >= 0 && data.row < N && data.col >= 0 && data.col < N &&
        board[data.row][data.col] === -1
      ) {
        placeStone(data.row, data.col, aiSide, telemetry);
      } else {
        throw new Error('Engine trả về tọa độ không hợp lệ');
      }
    } catch (err) {
      if (mySeq !== requestSeq) return;
      aiThinking = false;
      stopThinkingTimer();
      lastAiError = err.message || 'Lỗi không xác định';
      syncBoardCursorStates();
      updateStatusUI();
    }
  }

  function commitHumanMove(r, c) {
    if (!isBoardPlayable() || board[r][c] !== -1) return;
    placeStone(r, c, humanSide);
    if (!gameOver) {
      requestAiMove();
    }
  }

  function onCellClick(r, c) {
    if (!isBoardPlayable()) {
      if (!isLiveView()) {
        showToast('Đang xem lại kỳ phổ — nhấn "Về nước mới nhất" để đánh tiếp');
      }
      return;
    }
    if (board[r][c] !== -1) return;

    if (prefs.tapConfirm) {
      if (pendingCell && pendingCell.row === r && pendingCell.col === c) {
        commitHumanMove(r, c);
      } else {
        pendingCell = { row: r, col: c };
        renderPendingCell();
      }
    } else {
      commitHumanMove(r, c);
    }
  }

  async function cancelEngine() {
    requestSeq++;
    const wasThinking = aiThinking;
    aiThinking = false;
    stopThinkingTimer();
    if (wasThinking) {
      try {
        await fetch('/api/cancel', { method: 'POST' });
      } catch (_) {}
    }
  }

  async function resetGame(nextHumanSide = humanSide) {
    await cancelEngine();
    humanSide = nextHumanSide === 1 ? 1 : 0;
    prefs.side = humanSide;
    savePrefs();
    syncSegmentedControls();

    board = Array.from({ length: N }, () => Array(N).fill(-1));
    moves = [];
    turn = 0;
    gameOver = false;
    winLine = [];
    winnerSide = null;
    recordedOutcome = null;
    lastAiError = null;
    viewIndex = null;
    hoveredMoveIdx = null;
    pendingCell = null;
    winOverlay.classList.add('hidden');
    if (timerId) clearInterval(timerId);
    timerId = null;
    startTs = null;
    timerText.textContent = '0:00';

    renderStones();
    renderKifu();
    renderSubbars();
    renderTelemetry(null);
    updateStatusUI();

    if (humanSide === 1) {
      requestAiMove();
    }
  }

  async function undoMove() {
    const hasHumanMove = moves.some((m) => m.side === humanSide);
    if (!hasHumanMove) return;

    await cancelEngine();
    lastAiError = null;
    gameOver = false;
    winLine = [];
    winnerSide = null;
    revertOutcomeIfNeeded();
    viewIndex = null;
    hoveredMoveIdx = null;
    pendingCell = null;
    winOverlay.classList.add('hidden');

    let pops = 0;
    while (moves.length > 0) {
      const m = moves.pop();
      board[m.row][m.col] = -1;
      turn = m.side;
      pops++;
      if (turn === humanSide && pops >= 1) break;
    }

    renderStones();
    renderKifu();
    renderSubbars();
    renderTelemetry(findLatestTelemetryUpTo(moves.length));
    updateStatusUI();
  }

  // ---------- Event Bindings ----------
  btnNewGame.addEventListener('click', () => confirmResetIfNeeded(() => resetGame()));
  btnOverlayRematch.addEventListener('click', () => resetGame());
  btnPostRematch.addEventListener('click', () => resetGame());
  btnOverlayView.addEventListener('click', () => {
    winOverlay.classList.add('hidden');
    renderSubbars();
  });
  btnUndo.addEventListener('click', undoMove);
  btnRetryAi.addEventListener('click', () => {
    lastAiError = null;
    updateStatusUI();
    requestAiMove();
  });

  btnResetScore.addEventListener('click', () => {
    sessionScore.human = 0;
    sessionScore.ai = 0;
    sessionScore.draw = 0;
    saveScore();
    renderSessionScore();
    showToast('Đã đặt lại tỷ số phiên');
  });

  btnCopyKifu.addEventListener('click', copyKifu);
  btnReturnLive.addEventListener('click', () => setViewIndex(null));
  btnCancelPending.addEventListener('click', () => {
    pendingCell = null;
    renderPendingCell();
  });
  btnConfirmPending.addEventListener('click', () => {
    if (pendingCell) commitHumanMove(pendingCell.row, pendingCell.col);
  });

  btnNavFirst.addEventListener('click', () => setViewIndex(0));
  btnNavPrev.addEventListener('click', () => setViewIndex(shownMoveCount() - 1));
  btnNavNext.addEventListener('click', () => setViewIndex(shownMoveCount() + 1));
  btnNavLast.addEventListener('click', () => setViewIndex(null));

  document.querySelectorAll('.swatch[data-theme]').forEach((btn) => {
    btn.addEventListener('click', () => applyTheme(btn.dataset.theme));
  });

  document.querySelectorAll('.seg-btn[data-side]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const chosen = Number(btn.dataset.side);
      if (chosen === humanSide) return;
      confirmResetIfNeeded(() => resetGame(chosen));
    });
  });

  document.querySelectorAll('.seg-btn[data-level]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const chosen = btn.dataset.level;
      if (!VALID_LEVELS.has(chosen) || chosen === level) return;
      level = chosen;
      prefs.level = level;
      savePrefs();
      syncSegmentedControls();
      if (moves.length > 0 && !gameOver) {
        showToast('Độ khó mới áp dụng từ nước AI tiếp theo');
      }
    });
  });

  btnNumbers.addEventListener('click', () => {
    prefs.showNumbers = !prefs.showNumbers;
    savePrefs();
    renderNumbersButton();
    renderStones();
  });

  btnSound.addEventListener('click', () => {
    prefs.soundOn = !prefs.soundOn;
    savePrefs();
    renderSoundButton();
    if (prefs.soundOn) playStoneSound();
  });

  chkTapConfirm.checked = prefs.tapConfirm;
  chkTapConfirm.addEventListener('change', () => {
    prefs.tapConfirm = chkTapConfirm.checked;
    savePrefs();
    if (!prefs.tapConfirm) {
      pendingCell = null;
      renderPendingCell();
    }
  });

  // Modals
  btnConfirmCancel.addEventListener('click', () => {
    confirmAction = null;
    closeModal(confirmModal);
  });
  btnConfirmOk.addEventListener('click', () => {
    const fn = confirmAction;
    confirmAction = null;
    closeModal(confirmModal);
    if (fn) fn();
  });
  confirmModal.addEventListener('click', (e) => {
    if (e.target === confirmModal) {
      confirmAction = null;
      closeModal(confirmModal);
    }
  });

  btnShortcuts.addEventListener('click', () => openModal(shortcutsModal, btnCloseShortcuts));
  btnCloseShortcuts.addEventListener('click', () => closeModal(shortcutsModal));
  shortcutsModal.addEventListener('click', (e) => {
    if (e.target === shortcutsModal) closeModal(shortcutsModal);
  });

  // Prevent mouse clicks on the SVG board from auto-scrolling the page on focus
  svg.addEventListener('mousedown', (e) => {
    e.preventDefault();
  });

  // Keyboard navigation on SVG board
  svg.addEventListener('focus', () => {
    kbActive = true;
    renderKbCursor();
    if (!hoverCoord) updateCoordHighlight(kbCursor);
  });
  svg.addEventListener('blur', () => {
    kbActive = false;
    renderKbCursor();
    if (!hoverCoord) updateCoordHighlight(null);
  });
  svg.addEventListener('keydown', (e) => {
    let handled = true;
    if (e.key === 'ArrowUp') kbCursor.row = Math.max(0, kbCursor.row - 1);
    else if (e.key === 'ArrowDown') kbCursor.row = Math.min(N - 1, kbCursor.row + 1);
    else if (e.key === 'ArrowLeft') kbCursor.col = Math.max(0, kbCursor.col - 1);
    else if (e.key === 'ArrowRight') kbCursor.col = Math.min(N - 1, kbCursor.col + 1);
    else if (e.key === 'Enter' || e.key === ' ') {
      if (isBoardPlayable() && board[kbCursor.row][kbCursor.col] === -1) {
        commitHumanMove(kbCursor.row, kbCursor.col);
      }
    } else {
      handled = false;
    }
    if (handled) {
      e.preventDefault();
      e.stopPropagation();
      kbActive = true;
      renderKbCursor();
      updateCoordHighlight(kbCursor);
    }
  });

  // Global keyboard shortcuts
  window.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') {
      if (!shortcutsModal.classList.contains('hidden')) {
        closeModal(shortcutsModal);
        return;
      }
      if (!confirmModal.classList.contains('hidden')) {
        confirmAction = null;
        closeModal(confirmModal);
        return;
      }
      if (pendingCell) {
        pendingCell = null;
        renderPendingCell();
      }
      return;
    }

    const modalOpen = !shortcutsModal.classList.contains('hidden') || !confirmModal.classList.contains('hidden');
    if (e.key === '?' && !e.ctrlKey && !e.metaKey) {
      e.preventDefault();
      if (!shortcutsModal.classList.contains('hidden')) closeModal(shortcutsModal);
      else openModal(shortcutsModal, btnCloseShortcuts);
      return;
    }
    if (modalOpen) return;

    const tag = (e.target && e.target.tagName) ? e.target.tagName.toLowerCase() : '';
    if (tag === 'input' || tag === 'textarea' || tag === 'select') return;

    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z') {
      e.preventDefault();
      undoMove();
      return;
    }

    if (e.key.toLowerCase() === 'n' && !e.ctrlKey && !e.metaKey && !e.altKey) {
      e.preventDefault();
      prefs.showNumbers = !prefs.showNumbers;
      savePrefs();
      renderNumbersButton();
      renderStones();
      return;
    }

    if (moves.length > 0 && document.activeElement !== svg) {
      if (e.key === 'ArrowLeft') {
        e.preventDefault();
        setViewIndex(shownMoveCount() - 1);
      } else if (e.key === 'ArrowRight') {
        e.preventDefault();
        setViewIndex(shownMoveCount() + 1);
      } else if (e.key === 'Home') {
        e.preventDefault();
        setViewIndex(0);
      } else if (e.key === 'End') {
        e.preventDefault();
        setViewIndex(null);
      }
    }
  });

  // ---------- Init ----------
  applyTheme(prefs.theme);
  renderNumbersButton();
  renderSoundButton();
  syncSegmentedControls();
  renderSessionScore();
  buildBoardBase();
  resetGame(humanSide);
})();
