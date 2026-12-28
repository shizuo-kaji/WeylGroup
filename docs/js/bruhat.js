/**
 * Interactive Strong Bruhat Order Hasse Diagram (crisp vector SVG).
 * Graded vertically from w_0 (top) down to e (bottom).
 */

import { formatWordCompact } from './algebra.js';

const SVG_NS = 'http://www.w3.org/2000/svg';

function svgEl(tag, attrs = {}) {
  const el = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, String(v));
  return el;
}

function layoutBruhatNodes(system) {
  const maxLen = system.maxLength;
  const maxLevelWidth = Math.max(...system.levels.map((lvl) => lvl.length));

  const colGap = maxLevelWidth >= 5 ? 118 : 148;
  const rowGap = maxLen >= 6 ? 78 : 96;
  const padX = 76;
  const padY = 48;

  const width = padX * 2 + Math.max(2, maxLevelWidth - 1) * colGap;
  const height = padY * 2 + maxLen * rowGap;

  // For rank 2 (dihedral groups), each middle level has 2 elements:
  // put words starting with 1 on the left and words starting with 2 on the right!
  const pos = new Array(system.size);
  for (let l = 0; l <= maxLen; l++) {
    const level = system.levels[l].slice();
    const y = padY + (maxLen - l) * rowGap;

    if (system.rank === 2) {
      level.sort((a, b) => {
        const wa = system.words[a][0] || 0;
        const wb = system.words[b][0] || 0;
        return wa - wb;
      });
    } else {
      // For A3: sort by barycenter of lower covers for cleaner crossing structure
      if (l > 0) {
        level.sort((a, b) => {
          const avg = (k) => {
            const lc = system.lowerCovers[k];
            if (lc.length === 0) return width / 2;
            return lc.reduce((s, e) => s + pos[e.to].x, 0) / lc.length;
          };
          const da = avg(a) - avg(b);
          if (Math.abs(da) > 1e-3) return da;
          return system.words[a].join(',').localeCompare(system.words[b].join(','));
        });
      }
    }

    const span = (level.length - 1) * colGap;
    const xStart = width / 2 - span / 2;
    level.forEach((k, idx) => {
      pos[k] = { x: xStart + idx * colGap, y };
    });
  }

  return { pos, width, height, padX, padY, rowGap };
}

export function renderBruhatDiagram(container, system, state, callbacks) {
  container.replaceChildren();
  const { pos, width, height, padY, rowGap } = layoutBruhatNodes(system);
  const svg = svgEl('svg', {
    viewBox: `0 0 ${width} ${height}`,
    role: 'group',
    'aria-label': `${system.spec.label} strong Bruhat order Hasse diagram`,
  });

  const active = state.hovered !== null ? state.hovered : state.selected;
  const lowerSet = new Set(system.bruhatLowerSet(active));
  const upperSet = new Set(system.bruhatUpperSet(active));

  // Subtle rank guide lines on the left
  for (let l = 0; l <= system.maxLength; l++) {
    const y = padY + (system.maxLength - l) * rowGap;
    svg.appendChild(svgEl('line', {
      x1: 38,
      y1: y,
      x2: width - 22,
      y2: y,
      stroke: '#ece8df',
      'stroke-width': 1,
    }));
    const rl = svgEl('text', {
      x: 20,
      y,
      'text-anchor': 'middle',
      'dominant-baseline': 'central',
      'font-family': 'JetBrains Mono, ui-monospace, monospace',
      'font-size': 10.5,
      fill: '#75808e',
    });
    rl.textContent = `ℓ=${l}`;
    svg.appendChild(rl);
  }

  // Edges
  const edgeGroup = svgEl('g');
  const labelGroup = svgEl('g');
  const nodeR = system.size > 16 ? 19 : 22;

  for (const e of system.coverEdges) {
    const p1 = pos[e.from];
    const p2 = pos[e.to];
    const inLower = lowerSet.has(e.from) && lowerSet.has(e.to);
    const inUpper = upperSet.has(e.from) && upperSet.has(e.to);
    const isSimple = e.root.isSimple;

    let stroke = '#b8b2a5';
    let strokeWidth = isSimple ? 1.5 : 1.05;
    let opacity = system.size > 16 ? 0.32 : 0.62;
    if (inLower) {
      stroke = '#0f766e';
      strokeWidth = isSimple ? 2.4 : 1.9;
      opacity = 0.92;
    } else if (inUpper) {
      stroke = '#6d28d9';
      strokeWidth = isSimple ? 2.4 : 1.9;
      opacity = 0.92;
    }

    const attrs = {
      x1: p1.x.toFixed(1),
      y1: p1.y.toFixed(1),
      x2: p2.x.toFixed(1),
      y2: p2.y.toFixed(1),
      stroke,
      'stroke-width': strokeWidth,
      'stroke-opacity': opacity,
      class: 'bruhat-edge',
    };
    if (state.dashNonSimple && !isSimple) {
      attrs['stroke-dasharray'] = '4 3';
    }
    edgeGroup.appendChild(svgEl('line', attrs));

    // Edge reflection labels (show all for <= 12 elements, or only active interval edges for A3)
    const showLbl = state.showEdgeLabels && (system.size <= 12 || inLower || inUpper);
    if (showLbl) {
      // Place label slightly offset from midpoint toward upper endpoint to avoid collisions
      const t = system.size <= 12 ? (e.from < e.to ? 0.42 : 0.58) : 0.5;
      let mx = p1.x + (p2.x - p1.x) * t;
      let my = p1.y + (p2.y - p1.y) * t;
      // Horizontal nudge for straight vertical edges
      if (Math.abs(p1.x - p2.x) < 1) mx -= 22;
      else if (Math.abs(p1.x - p2.x) < 150) {
        // Nudge away from center slightly
        my -= 1;
      }

      const bg = svgEl('rect', {
        x: (mx - 15).toFixed(1),
        y: (my - 7).toFixed(1),
        width: 30,
        height: 14,
        rx: 3,
        fill: '#fdfcfa',
        'fill-opacity': 0.88,
        'pointer-events': 'none',
      });
      // Adjust width for longer labels like 3α₁+2α₂
      const txt = e.root.label;
      const bw = Math.max(20, txt.length * 6.1 + 6);
      bg.setAttribute('x', (mx - bw / 2).toFixed(1));
      bg.setAttribute('width', bw.toFixed(1));
      labelGroup.appendChild(bg);

      const lbl = svgEl('text', {
        x: mx.toFixed(1),
        y: my.toFixed(1),
        class: 'bruhat-edge-label',
        fill: inLower ? '#0f766e' : inUpper ? '#6d28d9' : '#64748b',
        'font-weight': inLower || inUpper ? 700 : 400,
      });
      lbl.textContent = txt;
      labelGroup.appendChild(lbl);
    }
  }
  svg.appendChild(edgeGroup);
  svg.appendChild(labelGroup);

  // Nodes
  const nodeGroup = svgEl('g');
  for (let k = 0; k < system.size; k++) {
    const p = pos[k];
    const isSel = k === state.selected;
    const isActive = k === active;
    const inLower = lowerSet.has(k);
    const inUpper = upperSet.has(k);

    let fill = '#ffffff';
    let stroke = '#8e98a4';
    let textFill = '#1c2430';
    let strokeW = 1.6;
    if (isSel || isActive) {
      fill = '#fef3e2';
      stroke = '#b45309';
      textFill = '#92400e';
      strokeW = 2.6;
    } else if (inLower) {
      fill = '#e4f4f1';
      stroke = '#0f766e';
      textFill = '#0f766e';
      strokeW = 2.0;
    } else if (inUpper) {
      fill = '#f0eafe';
      stroke = '#6d28d9';
      textFill = '#6d28d9';
      strokeW = 2.0;
    }

    const g = svgEl('g', {
      class: 'bruhat-node',
      role: 'button',
      tabindex: '0',
      'data-bruhat-idx': String(k),
      'aria-pressed': isSel ? 'true' : 'false',
      'aria-label': `Element ${formatWordCompact(system.words[k])}, length ${system.lengths[k]}`,
    });
    g.appendChild(svgEl('circle', {
      cx: p.x.toFixed(1),
      cy: p.y.toFixed(1),
      r: isSel ? nodeR + 2 : nodeR,
      fill,
      stroke,
      'stroke-width': strokeW,
    }));

    const lbl = svgEl('text', {
      x: p.x.toFixed(1),
      y: p.y.toFixed(1),
      'text-anchor': 'middle',
      'dominant-baseline': 'central',
      'font-family': 'JetBrains Mono, ui-monospace, monospace',
      'font-size': system.words[k].length >= 5 ? 8.8 : system.words[k].length >= 4 ? 9.8 : 11,
      'font-weight': isSel || isActive || k === 0 || k === system.longest ? 700 : 500,
      fill: textFill,
      'pointer-events': 'none',
    });
    lbl.textContent = formatWordCompact(system.words[k]);
    g.appendChild(lbl);

    g.addEventListener('click', () => callbacks.onSelect(k));
    g.addEventListener('mouseenter', () => callbacks.onHover(k));
    g.addEventListener('mouseleave', () => callbacks.onHover(null));
    g.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter' || ev.key === ' ') {
        ev.preventDefault();
        callbacks.onSelect(k);
      }
    });
    nodeGroup.appendChild(g);
  }
  svg.appendChild(nodeGroup);

  container.appendChild(svg);
}
