/**
 * Main application coordinator for the WeylGroup interactive web demo.
 * Zero-build ES2022 modules, synchronized state across chambers, Bruhat order,
 * and BGG / Demazure operators.
 */

import {
  ROOT_SYSTEM_ORDER,
  buildWeylSystem,
  formatWeightLinear,
  formatWord,
  formatWordCompact,
} from './algebra.js';
import { renderBruhatDiagram } from './bruhat.js';
import {
  createA3CanvasView,
  renderChambers2D,
  renderDynkinDiagram,
} from './chambers.js';
import { STRINGS } from './i18n.js';
import { createOperatorsController } from './operators.js';

function subStr(n) {
  return String(n).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)]);
}

const systems = new Map();
for (const id of ROOT_SYSTEM_ORDER) {
  systems.set(id, buildWeylSystem(id));
}

const state = {
  lang: 'en',
  systemId: 'A2',
  tab: 'chambers', // 'chambers' | 'bruhat' | 'operators'
  selected: 1, // start on s_1 so users immediately see nontrivial inversion & walls
  hovered: null,
  showRoots: true,
  showWeights: false,
  showLabels: true,
  showPlanes: true,
  showOrbit: true,
  showEdgeLabels: true,
  dashNonSimple: true,
};

let a3View = null;
let opsController = null;

function currentSystem() {
  return systems.get(state.systemId);
}

function currentStrings() {
  return STRINGS[state.lang];
}

// ---------------------------------------------------------------------------
// DOM References
// ---------------------------------------------------------------------------

const el = {
  langBtns: document.querySelectorAll('[data-lang]'),
  typeSelector: document.getElementById('type-selector'),
  statOrder: document.getElementById('stat-order'),
  statRank: document.getElementById('stat-rank'),
  statPosRoots: document.getElementById('stat-pos-roots'),
  statMaxLen: document.getElementById('stat-max-len'),
  statBraid: document.getElementById('stat-braid'),
  tabBtns: document.querySelectorAll('[data-tab]'),
  tabPanes: document.querySelectorAll('.tab-pane'),
  chambersSubtitle: document.getElementById('chambers-subtitle'),
  chambersStage: document.getElementById('chambers-stage'),
  chambersLegend: document.getElementById('chambers-legend'),
  optShowRoots: document.getElementById('opt-show-roots'),
  optShowWeights: document.getElementById('opt-show-weights'),
  optShowWeightsWrap: document.getElementById('opt-show-weights-wrap'),
  optShowLabels: document.getElementById('opt-show-labels'),
  optShowPlanes: document.getElementById('opt-show-planes'),
  optShowPlanesWrap: document.getElementById('opt-show-planes-wrap'),
  optShowOrbit: document.getElementById('opt-show-orbit'),
  optShowOrbitWrap: document.getElementById('opt-show-orbit-wrap'),
  optResetView: document.getElementById('opt-reset-view'),
  bruhatStage: document.getElementById('bruhat-stage'),
  bruhatStats: document.getElementById('bruhat-stats'),
  optEdgeLabels: document.getElementById('opt-edge-labels'),
  optNonSimpleDashed: document.getElementById('opt-non-simple-dashed'),
  // Inspector
  inspWord: document.getElementById('insp-word'),
  inspLen: document.getElementById('insp-len'),
  inspInv: document.getElementById('insp-inv'),
  inspLeftBtns: document.getElementById('insp-left-btns'),
  inspRightBtns: document.getElementById('insp-right-btns'),
  inspInversions: document.getElementById('insp-inversions'),
  inspDescents: document.getElementById('insp-descents'),
  inspWeight: document.getElementById('insp-weight'),
  inspResetBtn: document.getElementById('insp-reset-btn'),
  inspLongestBtn: document.getElementById('insp-longest-btn'),
  dynkinBox: document.getElementById('dynkin-box'),
  cartanTable: document.getElementById('cartan-table'),
  ambientNote: document.getElementById('ambient-note'),
};

// ---------------------------------------------------------------------------
// Translation & Static Labels
// ---------------------------------------------------------------------------

function applyI18n() {
  const s = currentStrings();
  document.documentElement.lang = state.lang;
  for (const node of document.querySelectorAll('[data-i18n]')) {
    const key = node.dataset.i18n;
    if (s[key] !== undefined) node.textContent = s[key];
  }
  for (const btn of el.langBtns) {
    const isActive = btn.dataset.lang === state.lang;
    btn.classList.toggle('active', isActive);
    btn.setAttribute('aria-pressed', isActive ? 'true' : 'false');
  }
  document.title = s.siteTitle;
}

// ---------------------------------------------------------------------------
// System Bar & Dynkin / Cartan Card
// ---------------------------------------------------------------------------

function buildTypeSelector() {
  el.typeSelector.replaceChildren();
  for (const id of ROOT_SYSTEM_ORDER) {
    const sys = systems.get(id);
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.dataset.system = id;
    btn.textContent = sys.spec.label;
    const isActive = id === state.systemId;
    btn.classList.toggle('active', isActive);
    btn.setAttribute('aria-pressed', isActive ? 'true' : 'false');
    btn.addEventListener('click', () => switchSystem(id));
    el.typeSelector.appendChild(btn);
  }
}

function renderSystemMeta() {
  const sys = currentSystem();
  el.statOrder.textContent = String(sys.size);
  el.statRank.textContent = String(sys.rank);
  el.statPosRoots.textContent = String(sys.positiveRoots.length);
  el.statMaxLen.textContent = String(sys.maxLength);

  // Compact Coxeter order summary
  const parts = [];
  for (let i = 0; i < sys.rank; i++) {
    for (let j = i + 1; j < sys.rank; j++) {
      const m = sys.spec.coxeter[i][j];
      if (m >= 3) parts.push(`m${subStr(i + 1)}${subStr(j + 1)}=${m}`);
    }
  }
  el.statBraid.textContent = parts.join(', ');

  for (const btn of el.typeSelector.querySelectorAll('button')) {
    const isActive = btn.dataset.system === state.systemId;
    btn.classList.toggle('active', isActive);
    btn.setAttribute('aria-pressed', isActive ? 'true' : 'false');
  }

  // Dynkin diagram & Cartan matrix
  renderDynkinDiagram(el.dynkinBox, sys);
  el.cartanTable.replaceChildren();
  for (let i = 0; i < sys.rank; i++) {
    const tr = document.createElement('tr');
    for (let j = 0; j < sys.rank; j++) {
      const td = document.createElement('td');
      if (i === j) td.className = 'diag';
      const val = sys.cartan[i][j];
      td.textContent = val < 0 ? `−${Math.abs(val)}` : String(val);
      tr.appendChild(td);
    }
    el.cartanTable.appendChild(tr);
  }
  el.ambientNote.textContent = sys.spec.ambientNote[state.lang];
}

// ---------------------------------------------------------------------------
// Inspector Sidebar
// ---------------------------------------------------------------------------

function renderInspector() {
  const sys = currentSystem();
  const s = currentStrings();
  const k = state.hovered !== null ? state.hovered : state.selected;
  const word = sys.words[k];

  el.inspWord.textContent = formatWord(word);
  el.inspLen.textContent = `ℓ = ${sys.lengths[k]}`;
  el.inspInv.textContent = formatWord(sys.words[sys.inverse[k]]);
  el.inspWeight.textContent = formatWeightLinear(sys.vectors[k]);

  const prevFocus = document.activeElement;
  const focusLeft = prevFocus?.dataset?.leftIdx || null;
  const focusRight = prevFocus?.dataset?.rightIdx || null;

  // Left action s_i · w
  el.inspLeftBtns.replaceChildren();
  for (let p = 0; p < sys.rank; p++) {
    const label = sys.spec.indexSet[p];
    const target = sys.left[p][k];
    const delta = sys.lengths[target] - sys.lengths[k];
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.dataset.leftIdx = String(p);
    btn.className = 'btn btn-sm';
    btn.textContent = `s${subStr(label)}·w (${delta > 0 ? '+1' : '−1'})`;
    btn.title = `s${subStr(label)}·w = ${formatWord(sys.words[target])}`;
    btn.addEventListener('click', () => selectElement(target));
    el.inspLeftBtns.appendChild(btn);
  }

  // Right action w · s_i
  el.inspRightBtns.replaceChildren();
  for (let p = 0; p < sys.rank; p++) {
    const label = sys.spec.indexSet[p];
    const target = sys.right[p][k];
    const delta = sys.lengths[target] - sys.lengths[k];
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.dataset.rightIdx = String(p);
    btn.className = 'btn btn-sm';
    btn.textContent = `w·s${subStr(label)} (${delta > 0 ? '+1' : '−1'})`;
    btn.title = `w·s${subStr(label)} = ${formatWord(sys.words[target])}`;
    btn.addEventListener('click', () => selectElement(target));
    el.inspRightBtns.appendChild(btn);
  }

  if (focusLeft !== null) {
    el.inspLeftBtns.querySelector(`[data-left-idx="${focusLeft}"]`)?.focus();
  } else if (focusRight !== null) {
    el.inspRightBtns.querySelector(`[data-right-idx="${focusRight}"]`)?.focus();
  }

  // Inversion roots N(w)
  el.inspInversions.replaceChildren();
  const invs = sys.inversions[k];
  if (invs.length === 0) {
    const span = document.createElement('span');
    span.className = 'pill';
    span.textContent = '∅';
    el.inspInversions.appendChild(span);
  } else {
    for (const b of invs) {
      const span = document.createElement('span');
      span.className = 'pill inv';
      span.textContent = b.label;
      el.inspInversions.appendChild(span);
    }
  }

  // Descents
  const lDesc = sys.leftDescents(k).map((p) => sys.spec.indexSet[p]);
  const rDesc = sys.rightDescents(k).map((p) => sys.spec.indexSet[p]);
  el.inspDescents.replaceChildren();
  const lSpan = document.createElement('span');
  lSpan.className = 'pill descent';
  lSpan.textContent = `L: {${lDesc.join(', ') || '∅'}}`;
  const rSpan = document.createElement('span');
  rSpan.className = 'pill descent';
  rSpan.textContent = `R: {${rDesc.join(', ') || '∅'}}`;
  el.inspDescents.appendChild(lSpan);
  el.inspDescents.appendChild(rSpan);

  el.inspResetBtn.disabled = state.selected === 0;
  el.inspLongestBtn.disabled = state.selected === sys.longest;
  el.inspResetBtn.textContent = s.inspectorReset;
  el.inspLongestBtn.textContent = s.inspectorLongest;
}

// ---------------------------------------------------------------------------
// Chambers View
// ---------------------------------------------------------------------------

function renderChambersLegend() {
  const sys = currentSystem();
  const s = currentStrings();
  el.chambersLegend.replaceChildren();

  const addSwatch = (text, bg, border) => {
    const item = document.createElement('span');
    item.className = 'legend-item';
    const sw = document.createElement('span');
    sw.className = 'swatch';
    sw.style.background = bg;
    sw.style.borderColor = border;
    item.appendChild(sw);
    item.appendChild(document.createTextNode(text));
    el.chambersLegend.appendChild(item);
  };

  const addLine = (text, cls) => {
    const item = document.createElement('span');
    item.className = 'legend-item';
    const sw = document.createElement('span');
    sw.className = cls;
    item.appendChild(sw);
    item.appendChild(document.createTextNode(text));
    el.chambersLegend.appendChild(item);
  };

  addSwatch(s.legendFundamental, 'rgba(29,78,137,0.16)', '#1d4e89');
  addSwatch(s.legendSelected, 'rgba(180,83,9,0.24)', '#b45309');
  addLine(s.legendSeparating, 'swatch-line dashed');

  const simpleItem = document.createElement('span');
  simpleItem.className = 'legend-item';
  const simSw = document.createElement('span');
  simSw.className = 'swatch-line';
  simSw.style.borderTopColor = '#1d4e89';
  simSw.style.borderTopWidth = '2.5px';
  simpleItem.appendChild(simSw);
  simpleItem.appendChild(document.createTextNode(s.legendSimpleRoot));
  el.chambersLegend.appendChild(simpleItem);

  if (sys.positiveRoots.some((b) => b.hasMultipleLengths)) {
    const longItem = document.createElement('span');
    longItem.className = 'legend-item';
    const lsw = document.createElement('span');
    lsw.className = 'swatch-line';
    lsw.style.borderTopColor = '#334155';
    longItem.appendChild(lsw);
    longItem.appendChild(document.createTextNode(s.legendLongRoot));
    el.chambersLegend.appendChild(longItem);

    const shortItem = document.createElement('span');
    shortItem.className = 'legend-item';
    const ssw = document.createElement('span');
    ssw.className = 'swatch-line';
    ssw.style.borderTopColor = '#b45309';
    shortItem.appendChild(ssw);
    shortItem.appendChild(document.createTextNode(s.legendShortRoot));
    el.chambersLegend.appendChild(shortItem);
  }
}

function renderChambers(forceRebuild3D = false) {
  const sys = currentSystem();
  const s = currentStrings();
  const is3D = sys.dim === 3;

  el.chambersSubtitle.textContent = is3D ? s.chambersSubtitle3D : s.chambersSubtitle2D;
  el.optShowWeightsWrap.style.display = is3D ? 'none' : 'inline-flex';
  el.optShowOrbitWrap.style.display = is3D ? 'none' : 'inline-flex';
  el.optShowPlanesWrap.style.display = is3D ? 'inline-flex' : 'none';
  el.optResetView.style.display = is3D ? 'inline-flex' : 'none';

  renderChambersLegend();

  if (is3D) {
    if (!a3View || forceRebuild3D) {
      if (a3View) a3View.destroy();
      a3View = createA3CanvasView(el.chambersStage, sys, () => state, {
        onSelect: selectElement,
        onHover: setHovered,
      });
    } else {
      a3View.redraw();
    }
  } else {
    if (a3View) {
      a3View.destroy();
      a3View = null;
    }
    const focusChamber = document.activeElement?.dataset?.chamberIdx || null;
    renderChambers2D(el.chambersStage, sys, state, {
      onSelect: selectElement,
      onHover: setHovered,
    });
    if (focusChamber !== null) {
      el.chambersStage.querySelector(`[data-chamber-idx="${focusChamber}"]`)?.focus();
    }
  }
}

// ---------------------------------------------------------------------------
// Bruhat View
// ---------------------------------------------------------------------------

function renderBruhat() {
  const sys = currentSystem();
  const s = currentStrings();
  const active = state.hovered !== null ? state.hovered : state.selected;
  const lower = sys.bruhatLowerSet(active);
  const upper = sys.bruhatUpperSet(active);
  const lc = sys.lowerCovers[active];
  const uc = sys.upperCovers[active];

  el.bruhatStats.replaceChildren();
  const addCard = (cls, lbl, num) => {
    const c = document.createElement('div');
    c.className = 'bruhat-stat-card' + (cls ? ' ' + cls : '');
    const l = document.createElement('div');
    l.className = 'lbl';
    l.textContent = lbl;
    const n = document.createElement('div');
    n.className = 'num';
    n.textContent = String(num);
    c.appendChild(l);
    c.appendChild(n);
    el.bruhatStats.appendChild(c);
  };
  addCard('lower', s.bruhatLowerCount, `${lower.length} / ${sys.size}`);
  addCard('upper', s.bruhatUpperCount, `${upper.length} / ${sys.size}`);
  addCard('', s.bruhatLowerCovers, lc.length ? lc.map((e) => formatWordCompact(sys.words[e.to])).join(', ') : '—');
  addCard('', s.bruhatUpperCovers, uc.length ? uc.map((e) => formatWordCompact(sys.words[e.to])).join(', ') : '—');
  addCard('', s.bruhatEdgeCount, sys.coverEdges.length);

  const focusBruhat = document.activeElement?.dataset?.bruhatIdx || null;
  renderBruhatDiagram(el.bruhatStage, sys, state, {
    onSelect: selectElement,
    onHover: setHovered,
  });
  if (focusBruhat !== null) {
    el.bruhatStage.querySelector(`[data-bruhat-idx="${focusBruhat}"]`)?.focus();
  }
}

// ---------------------------------------------------------------------------
// State Transitions
// ---------------------------------------------------------------------------

function selectElement(k) {
  const sys = currentSystem();
  if (k < 0 || k >= sys.size) return;
  state.selected = k;
  state.hovered = null;
  renderActiveViews();
}

function setHovered(k) {
  if (state.hovered === k) return;
  state.hovered = k;
  renderInspector();
  if (state.tab === 'chambers') renderChambers(false);
  else if (state.tab === 'bruhat') renderBruhat();
}

function switchSystem(id) {
  if (id === state.systemId) return;
  state.systemId = id;
  state.selected = 1;
  state.hovered = null;
  renderSystemMeta();
  if (opsController) opsController.onSystemChange();
  renderActiveViews(true);
}

function switchTab(tab) {
  state.tab = tab;
  state.hovered = null;
  for (const btn of el.tabBtns) {
    const isActive = btn.dataset.tab === tab;
    btn.classList.toggle('active', isActive);
    btn.setAttribute('aria-selected', isActive ? 'true' : 'false');
  }
  for (const pane of el.tabPanes) {
    pane.classList.toggle('active', pane.id === `pane-${tab}`);
  }
  renderActiveViews(false);
}

function renderActiveViews(forceRebuild3D = false) {
  renderInspector();
  if (state.tab === 'chambers') renderChambers(forceRebuild3D);
  else if (state.tab === 'bruhat') renderBruhat();
  if (opsController) opsController.render();
}

// ---------------------------------------------------------------------------
// Initialization & Event Listeners
// ---------------------------------------------------------------------------

buildTypeSelector();
applyI18n();
renderSystemMeta();

opsController = createOperatorsController(
  {
    modeButtons: document.querySelectorAll('[data-mode]'),
    conventionBox: document.getElementById('ops-convention-box'),
    presetContainer: document.getElementById('ops-presets'),
    customInput: document.getElementById('ops-custom-input'),
    parseBtn: document.getElementById('ops-parse-btn'),
    parseError: document.getElementById('ops-parse-error'),
    currentExpr: document.getElementById('ops-current-expr'),
    opButtons: document.getElementById('ops-simple-buttons'),
    reflButtons: document.getElementById('ops-refl-buttons'),
    applyWordBtn: document.getElementById('ops-apply-word-btn'),
    undoBtn: document.getElementById('ops-undo-btn'),
    clearHistoryBtn: document.getElementById('ops-clear-btn'),
    checkSquareBtn: document.getElementById('ops-check-square-btn'),
    checkBraidBtn: document.getElementById('ops-check-braid-btn'),
    identityResult: document.getElementById('ops-identity-result'),
    historyList: document.getElementById('ops-history-list'),
  },
  () => ({
    system: currentSystem(),
    strings: currentStrings(),
    lang: state.lang,
    selected: state.selected,
  })
);

for (const btn of el.langBtns) {
  btn.addEventListener('click', () => {
    state.lang = btn.dataset.lang;
    applyI18n();
    renderSystemMeta();
    renderActiveViews(false);
  });
}

for (const btn of el.tabBtns) {
  btn.addEventListener('click', () => switchTab(btn.dataset.tab));
}

el.optShowRoots.addEventListener('change', () => {
  state.showRoots = el.optShowRoots.checked;
  renderChambers(false);
});
el.optShowWeights.addEventListener('change', () => {
  state.showWeights = el.optShowWeights.checked;
  renderChambers(false);
});
el.optShowLabels.addEventListener('change', () => {
  state.showLabels = el.optShowLabels.checked;
  renderChambers(false);
});
el.optShowPlanes.addEventListener('change', () => {
  state.showPlanes = el.optShowPlanes.checked;
  renderChambers(false);
});
el.optShowOrbit.addEventListener('change', () => {
  state.showOrbit = el.optShowOrbit.checked;
  renderChambers(false);
});
el.optResetView.addEventListener('click', () => {
  if (a3View) a3View.resetView();
});

el.optEdgeLabels.addEventListener('change', () => {
  state.showEdgeLabels = el.optEdgeLabels.checked;
  renderBruhat();
});
el.optNonSimpleDashed.addEventListener('change', () => {
  state.dashNonSimple = el.optNonSimpleDashed.checked;
  renderBruhat();
});

el.inspResetBtn.addEventListener('click', () => selectElement(0));
el.inspLongestBtn.addEventListener('click', () => selectElement(currentSystem().longest));

el.chambersStage.addEventListener('mouseleave', () => setHovered(null));
el.bruhatStage.addEventListener('mouseleave', () => setHovered(null));

renderActiveViews(true);
