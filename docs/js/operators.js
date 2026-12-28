/**
 * Safe DOM rendering helpers and interactive BGG / Demazure operator panel.
 * Zero innerHTML with dynamic content (XSS-safe).
 */

import {
  RAT_ONE,
  formatWord,
  getLaurentPresets,
  getPolyPresets,
  laurentApplyWord,
  laurentDemazure,
  laurentDemazureMinusOne,
  laurentEqual,
  laurentReflect,
  laurentTermsSorted,
  parseLaurent,
  parsePolynomial,
  polyApplyWordDD,
  polyDividedDiff,
  polyEqual,
  polyIsZero,
  polyReflect,
  polyScale,
  polyTermsSorted,
  ratEqual,
  ratNeg,
  ratToString,
} from './algebra.js';

function subStr(n) {
  return String(n).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)]);
}

/**
 * Append a mathematical polynomial / Laurent polynomial cleanly using DOM nodes
 * (real <sub> and <sup> tags, never innerHTML).
 */
export function renderMathExpr(container, exprMap, varPrefix, isLaurent = false) {
  container.replaceChildren();
  if (!exprMap || exprMap.size === 0) {
    container.textContent = '0';
    return;
  }

  const terms = isLaurent ? laurentTermsSorted(exprMap) : polyTermsSorted(exprMap);
  terms.forEach(({ exp, coef }, idx) => {
    const neg = coef.n < 0n;
    const absCoef = neg ? ratNeg(coef) : coef;

    if (idx === 0) {
      if (neg) container.appendChild(document.createTextNode('−'));
    } else {
      container.appendChild(document.createTextNode(neg ? ' − ' : ' + '));
    }

    const hasVars = exp.some((e) => e !== 0);
    if (!hasVars) {
      container.appendChild(document.createTextNode(ratToString(absCoef)));
      return;
    }

    if (!ratEqual(absCoef, RAT_ONE)) {
      if (absCoef.d === 1n) {
        container.appendChild(document.createTextNode(absCoef.n.toString()));
      } else {
        container.appendChild(document.createTextNode(`(${ratToString(absCoef)})`));
      }
    }

    exp.forEach((e, i) => {
      if (e === 0) return;
      const vEl = document.createElement('i');
      vEl.textContent = varPrefix;
      container.appendChild(vEl);
      const sub = document.createElement('sub');
      sub.textContent = String(i + 1);
      container.appendChild(sub);
      if (e !== 1) {
        const sup = document.createElement('sup');
        sup.textContent = e < 0 ? `−${Math.abs(e)}` : String(e);
        container.appendChild(sup);
      }
    });
  });
}

export function createOperatorsController(elements, getContext) {
  let mode = 'partial'; // 'partial' | 'demazure' | 'psi'
  let activePresetId = null;
  let currentExpr = null;
  let history = [];
  let identityState = null; // { ok: boolean, kind: 'square'|'braid', summary?: string }
  let parseErrorState = null; // { detail: string } | null

  function isLaurentMode() {
    return mode !== 'partial';
  }

  function varPrefix() {
    return isLaurentMode() ? 'X' : 'x';
  }

  function opSymbol(label) {
    if (mode === 'partial') return `∂${subStr(label)}`;
    if (mode === 'demazure') return `π${subStr(label)}`;
    return `(π${subStr(label)} − 1)`;
  }

  function loadInitialPreset() {
    const { system } = getContext();
    if (!isLaurentMode()) {
      const presets = getPolyPresets(system);
      // Prefer top-degree or G2 S_12 preset so users immediately see nontrivial exact division
      const pick =
        system.id === 'G2'
          ? presets.find((p) => p.id === 's12')
          : system.id === 'A2'
            ? presets.find((p) => p.id === 'x1sqx2')
            : presets.find((p) => p.id === 'top') || presets[0];
      activePresetId = pick.id;
      currentExpr = pick.poly;
      elements.customInput.value = pick.expr.includes('∏') ? '' : pick.expr;
    } else {
      const presets = getLaurentPresets(system);
      const pick = presets.find((p) => p.id === 'Xrho') || presets[0];
      activePresetId = pick.id;
      currentExpr = pick.laurent;
      elements.customInput.value = pick.expr;
    }
    history = [
      {
        kind: 'init',
        opLabel: null,
        result: currentExpr,
        numerator: null,
        divisor: null,
        exact: true,
      },
    ];
    identityState = null;
    parseErrorState = null;
  }

  function formatIdentityMessage(strings) {
    if (!identityState) return '';
    const { system } = getContext();
    const indexStr = system.spec.indexSet.join(', ');
    if (!identityState.ok) {
      return identityState.kind === 'braid'
        ? strings.verifyBraidFail
        : strings.verifyIdentityFail;
    }
    if (identityState.kind === 'braid') {
      return strings.verifyBraidOk + identityState.summary;
    }
    const tpl =
      mode === 'partial'
        ? strings.verifySquarePartialOk
        : mode === 'demazure'
          ? strings.verifySquarePiOk
          : strings.verifySquarePsiOk;
    return tpl.replace('{INDEX}', indexStr);
  }

  function applySimpleOperator(p) {
    const { system } = getContext();
    const label = system.spec.indexSet[p];
    let step;
    if (mode === 'partial') {
      step = polyDividedDiff(system, p, currentExpr);
    } else if (mode === 'demazure') {
      step = laurentDemazure(system, p, currentExpr);
    } else {
      step = laurentDemazureMinusOne(system, p, currentExpr);
    }
    currentExpr = step.result;
    history.push({
      kind: 'op',
      opLabel: opSymbol(label),
      input: step.input || null,
      result: step.result,
      numerator: step.numerator,
      divisor: step.divisor,
      exact: step.exact,
    });
    identityState = null;
    render();
  }

  function applySimpleReflection(p) {
    const { system } = getContext();
    const label = system.spec.indexSet[p];
    const next = isLaurentMode()
      ? laurentReflect(system, p, currentExpr)
      : polyReflect(system, p, currentExpr);
    currentExpr = next;
    history.push({
      kind: 'refl',
      opLabel: `s${subStr(label)}`,
      result: next,
      numerator: null,
      divisor: null,
      exact: true,
    });
    identityState = null;
    render();
  }

  function applySelectedWord() {
    const { system, selected } = getContext();
    const word = system.words[selected];
    if (word.length === 0) return;
    if (!isLaurentMode()) {
      const res = polyApplyWordDD(system, word, currentExpr);
      for (const s of res.steps) {
        history.push({
          kind: 'op',
          opLabel: opSymbol(s.label),
          result: s.result,
          numerator: s.numerator,
          divisor: s.divisor,
          exact: s.exact,
        });
      }
      currentExpr = res.result;
    } else {
      const res = laurentApplyWord(system, word, currentExpr, mode === 'psi');
      for (const s of res.steps) {
        history.push({
          kind: 'op',
          opLabel: opSymbol(s.label),
          result: s.result,
          numerator: s.numerator,
          divisor: s.divisor,
          exact: s.exact,
        });
      }
      currentExpr = res.result;
    }
    identityState = null;
    render();
  }

  function runSquareCheck() {
    const { system } = getContext();
    let ok = true;
    for (let p = 0; p < system.rank; p++) {
      if (mode === 'partial') {
        const s1 = polyDividedDiff(system, p, currentExpr);
        const s2 = polyDividedDiff(system, p, s1.result);
        if (!s1.exact || !s2.exact || !polyIsZero(s2.result)) ok = false;
      } else if (mode === 'demazure') {
        const s1 = laurentDemazure(system, p, currentExpr);
        const s2 = laurentDemazure(system, p, s1.result);
        if (!s1.exact || !s2.exact || !laurentEqual(s1.result, s2.result)) ok = false;
      } else {
        const s1 = laurentDemazureMinusOne(system, p, currentExpr);
        const s2 = laurentDemazureMinusOne(system, p, s1.result);
        if (!s1.exact || !s2.exact || !laurentEqual(s2.result, polyScale(s1.result, -1n))) ok = false;
      }
    }
    identityState = { ok, kind: 'square' };
    render();
  }

  function runBraidCheck() {
    const { system } = getContext();
    let ok = true;
    const summary = [];
    for (let p = 0; p < system.rank; p++) {
      for (let q = p + 1; q < system.rank; q++) {
        const m = system.spec.coxeter[p][q];
        const w1 = [];
        const w2 = [];
        for (let t = 0; t < m; t++) {
          w1.push(t % 2 === 0 ? p + 1 : q + 1);
          w2.push(t % 2 === 0 ? q + 1 : p + 1);
        }
        let eq = false;
        if (mode === 'partial') {
          const r1 = polyApplyWordDD(system, w1, currentExpr);
          const r2 = polyApplyWordDD(system, w2, currentExpr);
          eq = r1.steps.every((s) => s.exact) && r2.steps.every((s) => s.exact) && polyEqual(r1.result, r2.result);
        } else {
          const r1 = laurentApplyWord(system, w1, currentExpr, mode === 'psi');
          const r2 = laurentApplyWord(system, w2, currentExpr, mode === 'psi');
          eq = r1.steps.every((s) => s.exact) && r2.steps.every((s) => s.exact) && laurentEqual(r1.result, r2.result);
        }
        if (!eq) ok = false;
        summary.push(`${w1.map((i) => opSymbol(i)).join('')} = ${w2.map((i) => opSymbol(i)).join('')} (m=${m})`);
      }
    }
    identityState = { ok, kind: 'braid', summary: summary.join(' ; ') };
    render();
  }

  function parseCustom() {
    const { system } = getContext();
    const raw = elements.customInput.value;
    try {
      const parsed = isLaurentMode()
        ? parseLaurent(raw, system.rank)
        : parsePolynomial(raw, system.rank);
      activePresetId = null;
      currentExpr = parsed;
      history = [
        {
          kind: 'init',
          opLabel: null,
          result: parsed,
          numerator: null,
          divisor: null,
          exact: true,
        },
      ];
      identityState = null;
      parseErrorState = null;
      render();
    } catch (err) {
      parseErrorState = { detail: err.message };
      render();
    }
  }

  function render() {
    const { system, strings, selected } = getContext();
    const laurent = isLaurentMode();
    const prefix = varPrefix();
    const prevFocus = document.activeElement;
    const focusPreset = prevFocus?.dataset?.presetId || null;
    const focusOp = prevFocus?.dataset?.opIdx || null;
    const focusRefl = prevFocus?.dataset?.reflIdx || null;

    // Mode buttons
    for (const btn of elements.modeButtons) {
      const isActive = btn.dataset.mode === mode;
      btn.classList.toggle('active', isActive);
      btn.setAttribute('aria-pressed', isActive ? 'true' : 'false');
    }

    // Convention note
    elements.conventionBox.textContent =
      mode === 'partial'
        ? strings.opsConventionPoly
        : mode === 'demazure'
          ? strings.opsConventionLaurent
          : strings.opsConventionPsi;

    elements.customInput.placeholder = laurent
      ? strings.customPlaceholderLaurent
      : strings.customPlaceholderPoly;

    elements.parseError.textContent = parseErrorState
      ? strings.parseErrorPrefix + parseErrorState.detail
      : '';

    // Presets
    elements.presetContainer.replaceChildren();
    const presets = laurent ? getLaurentPresets(system) : getPolyPresets(system);
    for (const preset of presets) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.dataset.presetId = preset.id;
      btn.className = 'preset-btn' + (activePresetId === preset.id ? ' active' : '');
      btn.setAttribute('aria-pressed', activePresetId === preset.id ? 'true' : 'false');
      btn.textContent = preset.label;
      btn.title = preset.note[getContext().lang];
      btn.addEventListener('click', () => {
        activePresetId = preset.id;
        currentExpr = laurent ? preset.laurent : preset.poly;
        elements.customInput.value = preset.expr.includes('∏') ? '' : preset.expr;
        parseErrorState = null;
        history = [
          {
            kind: 'init',
            opLabel: null,
            result: currentExpr,
            numerator: null,
            divisor: null,
            exact: true,
          },
        ];
        identityState = null;
        render();
      });
      elements.presetContainer.appendChild(btn);
    }

    // Current expression
    renderMathExpr(elements.currentExpr, currentExpr, prefix, laurent);

    // Operator buttons
    elements.opButtons.replaceChildren();
    for (let p = 0; p < system.rank; p++) {
      const label = system.spec.indexSet[p];
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.dataset.opIdx = String(p);
      btn.className = 'btn btn-op';
      btn.textContent = opSymbol(label);
      btn.addEventListener('click', () => applySimpleOperator(p));
      elements.opButtons.appendChild(btn);
    }

    elements.reflButtons.replaceChildren();
    for (let p = 0; p < system.rank; p++) {
      const label = system.spec.indexSet[p];
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.dataset.reflIdx = String(p);
      btn.className = 'btn btn-op';
      btn.textContent = `s${subStr(label)}`;
      btn.addEventListener('click', () => applySimpleReflection(p));
      elements.reflButtons.appendChild(btn);
    }

    if (focusPreset !== null) {
      elements.presetContainer.querySelector(`[data-preset-id="${focusPreset}"]`)?.focus();
    } else if (focusOp !== null) {
      elements.opButtons.querySelector(`[data-op-idx="${focusOp}"]`)?.focus();
    } else if (focusRefl !== null) {
      elements.reflButtons.querySelector(`[data-refl-idx="${focusRefl}"]`)?.focus();
    }

    // Apply selected w word button
    const w = system.words[selected];
    const opPrefix = mode === 'partial' ? '∂' : mode === 'demazure' ? 'π' : 'ψ';
    const wordText = w.length === 0 ? 'e' : w.map((i) => subStr(i)).join('');
    elements.applyWordBtn.textContent = `${strings.applyWordBtn} (${opPrefix}${wordText})`;
    elements.applyWordBtn.disabled = w.length === 0;
    elements.applyWordBtn.title = `w = ${formatWord(w)}`;

    elements.undoBtn.disabled = history.length <= 1;

    // Identity check button text
    elements.checkSquareBtn.textContent =
      mode === 'partial'
        ? strings.checkSquareBtn
        : mode === 'demazure'
          ? strings.checkSquarePiBtn
          : strings.checkSquarePsiBtn;

    if (identityState) {
      elements.identityResult.textContent = formatIdentityMessage(strings);
      elements.identityResult.className = 'identity-result show ' + (identityState.ok ? 'ok' : 'fail');
    } else {
      elements.identityResult.className = 'identity-result';
      elements.identityResult.textContent = '';
    }

    // History list
    elements.historyList.replaceChildren();
    if (history.length === 0) {
      const empty = document.createElement('p');
      empty.className = 'history-empty';
      empty.textContent = strings.historyEmpty;
      elements.historyList.appendChild(empty);
      return;
    }

    // Show newest at top
    for (let idx = history.length - 1; idx >= 0; idx--) {
      const item = history[idx];
      const card = document.createElement('div');
      card.className = 'history-step';

      const head = document.createElement('div');
      head.className = 'history-step-head';

      const opSpan = document.createElement('span');
      opSpan.className = 'history-step-op';
      opSpan.textContent =
        item.kind === 'init' ? strings.stepInitial : `#${idx}  ${item.opLabel}`;
      head.appendChild(opSpan);

      if (item.kind === 'op') {
        const badge = document.createElement('span');
        badge.className = 'badge ' + (item.exact ? 'badge-ok' : 'badge-fail');
        badge.textContent = item.exact ? strings.exactVerified : strings.exactFailed;
        head.appendChild(badge);
      }
      card.appendChild(head);

      const resEl = document.createElement('div');
      resEl.className = 'math-output compact';
      renderMathExpr(resEl, item.result, prefix, laurent);
      card.appendChild(resEl);

      if (item.kind === 'op' && item.numerator && item.divisor) {
        const det = document.createElement('div');
        det.className = 'history-step-detail';

        const nLbl = document.createElement('span');
        nLbl.textContent = `${strings.stepNumerator}: `;
        det.appendChild(nLbl);
        const nSpan = document.createElement('span');
        renderMathExpr(nSpan, item.numerator, prefix, laurent);
        det.appendChild(nSpan);

        det.appendChild(document.createTextNode(`  |  ${strings.stepDivisor}: `));
        const dSpan = document.createElement('span');
        renderMathExpr(dSpan, item.divisor, prefix, laurent);
        det.appendChild(dSpan);

        card.appendChild(det);
      }

      elements.historyList.appendChild(card);
    }
  }

  // Bind controls
  for (const btn of elements.modeButtons) {
    btn.addEventListener('click', () => {
      if (btn.dataset.mode === mode) return;
      mode = btn.dataset.mode;
      loadInitialPreset();
      render();
    });
  }

  elements.parseBtn.addEventListener('click', parseCustom);
  elements.customInput.addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') parseCustom();
  });
  elements.applyWordBtn.addEventListener('click', applySelectedWord);
  elements.undoBtn.addEventListener('click', () => {
    if (history.length > 1) {
      history.pop();
      currentExpr = history[history.length - 1].result;
      identityState = null;
      render();
    }
  });
  elements.clearHistoryBtn.addEventListener('click', () => {
    if (history.length > 0) {
      history = [history[0]];
      currentExpr = history[0].result;
      identityState = null;
      parseErrorState = null;
    } else {
      loadInitialPreset();
    }
    render();
  });
  elements.checkSquareBtn.addEventListener('click', runSquareCheck);
  elements.checkBraidBtn.addEventListener('click', runBraidCheck);

  loadInitialPreset();
  render();

  return {
    onSystemChange() {
      loadInitialPreset();
      render();
    },
    render,
  };
}
