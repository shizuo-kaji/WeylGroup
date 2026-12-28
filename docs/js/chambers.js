/**
 * High-DPI Root System & Weyl Chamber visualizer:
 *   - 2D types (A2, B2, C2, G2): exact vector SVG with clickable chambers,
 *     reflection hyperplanes, inversion-wall highlighting, roots, weights,
 *     and orbit point w(rho).
 *   - 3D type (A3): rotatable high-DPI Canvas projection of the 24-vertex
 *     permutohedron (orbit of rho under S_4) with roots and simple/separating
 *     reflection planes.
 */

import { formatWordCompact } from './algebra.js';

const SVG_NS = 'http://www.w3.org/2000/svg';

function svgEl(tag, attrs = {}) {
  const el = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) {
    el.setAttribute(k, String(v));
  }
  return el;
}

function shortestArcAngles(v1, v2) {
  // Math angles in radians (-PI, PI]
  let a1 = Math.atan2(v1[1], v1[0]);
  let a2 = Math.atan2(v2[1], v2[0]);
  let diff = a2 - a1;
  while (diff <= -Math.PI) diff += 2 * Math.PI;
  while (diff > Math.PI) diff -= 2 * Math.PI;
  // Return start, end where start -> end goes counter-clockwise by |diff|
  if (diff >= 0) return { start: a1, end: a1 + diff, mid: a1 + diff / 2 };
  return { start: a2, end: a2 - diff, mid: a2 - diff / 2 };
}

function norm2(v) {
  return Math.hypot(v[0], v[1]);
}

export function renderDynkinDiagram(container, system) {
  container.replaceChildren();
  const spec = system.spec;
  const r = spec.rank;
  const spacing = 58;
  const padX = 28;
  const w = padX * 2 + (r - 1) * spacing;
  const h = 44;
  const cy = 22;

  const svg = svgEl('svg', {
    viewBox: `0 0 ${w} ${h}`,
    width: w,
    height: h,
    role: 'img',
    'aria-label': `${spec.label} Dynkin diagram`,
  });

  // Edges
  for (const e of spec.dynkinEdges) {
    const x1 = padX + e.from * spacing;
    const x2 = padX + e.to * spacing;
    if (e.mult === 1) {
      svg.appendChild(svgEl('line', { x1, y1: cy, x2, y2: cy, stroke: '#1c2430', 'stroke-width': 2 }));
    } else if (e.mult === 2) {
      svg.appendChild(svgEl('line', { x1, y1: cy - 3.2, x2, y2: cy - 3.2, stroke: '#1c2430', 'stroke-width': 1.7 }));
      svg.appendChild(svgEl('line', { x1, y1: cy + 3.2, x2, y2: cy + 3.2, stroke: '#1c2430', 'stroke-width': 1.7 }));
    } else if (e.mult === 3) {
      svg.appendChild(svgEl('line', { x1, y1: cy - 4.5, x2, y2: cy - 4.5, stroke: '#1c2430', 'stroke-width': 1.4 }));
      svg.appendChild(svgEl('line', { x1, y1: cy, x2, y2: cy, stroke: '#1c2430', 'stroke-width': 1.4 }));
      svg.appendChild(svgEl('line', { x1, y1: cy + 4.5, x2, y2: cy + 4.5, stroke: '#1c2430', 'stroke-width': 1.4 }));
    }
    if (e.arrow) {
      const mx = (x1 + x2) / 2;
      const dir = e.arrow === 'toRight' ? 1 : -1;
      const pts = `${mx - 5 * dir},${cy - 6} ${mx + 4 * dir},${cy} ${mx - 5 * dir},${cy + 6}`;
      svg.appendChild(svgEl('polyline', {
        points: pts,
        fill: 'none',
        stroke: '#1c2430',
        'stroke-width': 1.8,
        'stroke-linejoin': 'round',
      }));
    }
  }

  // Nodes
  for (let i = 0; i < r; i++) {
    const cx = padX + i * spacing;
    svg.appendChild(svgEl('circle', {
      cx,
      cy,
      r: 7,
      fill: '#ffffff',
      stroke: '#1d4e89',
      'stroke-width': 2.2,
    }));
    const lbl = svgEl('text', {
      x: cx,
      y: cy + 18,
      'text-anchor': 'middle',
      'font-family': 'JetBrains Mono, ui-monospace, monospace',
      'font-size': 10.5,
      fill: '#525d6b',
    });
    lbl.textContent = String(spec.indexSet[i]);
    svg.appendChild(lbl);
  }

  container.appendChild(svg);
}

export function renderChambers2D(container, system, state, callbacks) {
  container.replaceChildren();
  const size = 560;
  const cx = size / 2;
  const cy = size / 2;
  const chamberR = 232;

  // Determine uniform scale so longest root fits comfortably inside chamberR
  let maxRootLen = 0;
  for (const b of system.positiveRoots) {
    maxRootLen = Math.max(maxRootLen, norm2(b.euclid));
  }
  const rootScale = 152 / maxRootLen;

  const svg = svgEl('svg', {
    viewBox: `0 0 ${size} ${size}`,
    role: 'group',
    'aria-label': `${system.spec.label} root system and Weyl chambers`,
  });

  // Arrowhead markers
  const defs = svgEl('defs');
  const mkMarker = (id, color) => {
    const m = svgEl('marker', {
      id,
      viewBox: '0 0 10 10',
      refX: 8.5,
      refY: 5,
      markerWidth: 6.5,
      markerHeight: 6.5,
      orient: 'auto-start-reverse',
    });
    m.appendChild(svgEl('path', { d: 'M 0 1 L 10 5 L 0 9 z', fill: color }));
    return m;
  };
  defs.appendChild(mkMarker('arr-simple', '#1d4e89'));
  defs.appendChild(mkMarker('arr-pos-long', '#334155'));
  defs.appendChild(mkMarker('arr-pos-short', '#b45309'));
  defs.appendChild(mkMarker('arr-neg', '#94a3b8'));
  defs.appendChild(mkMarker('arr-weight', '#0f766e'));
  svg.appendChild(defs);

  // Subtle circular backdrop
  svg.appendChild(svgEl('circle', {
    cx,
    cy,
    r: chamberR,
    fill: '#ffffff',
    stroke: '#dcd8ce',
    'stroke-width': 1,
  }));

  const selected = state.selected;
  const hovered = state.hovered;
  const invSet = new Set(system.inversions[selected].map((b) => b.index));

  const w1 = system.spec.fundamentalWeightsEuclid[0];
  const w2 = system.spec.fundamentalWeightsEuclid[1];

  // 1. Chamber wedges
  const wedgeGroup = svgEl('g');
  for (let k = 0; k < system.size; k++) {
    const v1 = system.applyEuclid(k, w1);
    const v2 = system.applyEuclid(k, w2);
    const { start, end } = shortestArcAngles(v1, v2);
    // Convert math angles (y up) to SVG (y down)
    const sx = cx + chamberR * Math.cos(start);
    const sy = cy - chamberR * Math.sin(start);
    const ex = cx + chamberR * Math.cos(end);
    const ey = cy - chamberR * Math.sin(end);
    const d = `M ${cx} ${cy} L ${sx.toFixed(2)} ${sy.toFixed(2)} A ${chamberR} ${chamberR} 0 0 0 ${ex.toFixed(2)} ${ey.toFixed(2)} Z`;

    const isSelected = k === selected;
    const isFund = k === 0;
    const isHovered = k === hovered;

    let fill = '#f8f7f3';
    let opacity = system.lengths[k] % 2 === 0 ? 0.55 : 0.15;
    if (isFund) {
      fill = '#1d4e89';
      opacity = isSelected ? 0.22 : 0.12;
    }
    if (isSelected) {
      fill = '#b45309';
      opacity = 0.22;
    } else if (isHovered) {
      fill = '#1d4e89';
      opacity = 0.18;
    }

    const path = svgEl('path', {
      d,
      fill,
      'fill-opacity': opacity,
      stroke: 'none',
      class: 'chamber-wedge',
      role: 'button',
      tabindex: '0',
      'data-chamber-idx': String(k),
      'aria-label': `${formatWordCompact(system.words[k])}, length ${system.lengths[k]}`,
      'aria-pressed': isSelected ? 'true' : 'false',
    });
    path.addEventListener('click', () => callbacks.onSelect(k));
    path.addEventListener('mouseenter', () => callbacks.onHover(k));
    path.addEventListener('mouseleave', () => callbacks.onHover(null));
    path.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter' || ev.key === ' ') {
        ev.preventDefault();
        callbacks.onSelect(k);
      }
    });
    wedgeGroup.appendChild(path);
  }
  svg.appendChild(wedgeGroup);

  // 2. Reflection hyperplanes (lines orthogonal to positive roots)
  const wallGroup = svgEl('g', { 'pointer-events': 'none' });
  for (const b of system.positiveRoots) {
    const rLen = norm2(b.euclid);
    // Unit vector perpendicular to b.euclid
    const px = -b.euclid[1] / rLen;
    const py = b.euclid[0] / rLen;
    const isSep = invSet.has(b.index);
    const isSimple = b.isSimple;

    const x1 = cx - chamberR * px;
    const y1 = cy + chamberR * py;
    const x2 = cx + chamberR * px;
    const y2 = cy - chamberR * py;

    if (isSep) {
      wallGroup.appendChild(svgEl('line', {
        x1: x1.toFixed(2),
        y1: y1.toFixed(2),
        x2: x2.toFixed(2),
        y2: y2.toFixed(2),
        stroke: '#0f766e',
        'stroke-width': 2.6,
        'stroke-dasharray': '7 4',
        'stroke-opacity': 0.92,
      }));
    } else {
      wallGroup.appendChild(svgEl('line', {
        x1: x1.toFixed(2),
        y1: y1.toFixed(2),
        x2: x2.toFixed(2),
        y2: y2.toFixed(2),
        stroke: isSimple ? '#1d4e89' : '#b8b2a5',
        'stroke-width': isSimple ? 1.8 : 1.0,
        'stroke-opacity': isSimple ? 0.65 : 0.7,
      }));
    }
  }
  svg.appendChild(wallGroup);

  // 3. Fundamental weights (optional)
  if (state.showWeights) {
    const weightGroup = svgEl('g', { 'pointer-events': 'none' });
    const maxW = Math.max(norm2(w1), norm2(w2));
    const wScale = 128 / maxW;
    for (let i = 0; i < 2; i++) {
      const wv = system.spec.fundamentalWeightsEuclid[i];
      const tx = cx + wv[0] * wScale;
      const ty = cy - wv[1] * wScale;
      weightGroup.appendChild(svgEl('line', {
        x1: cx,
        y1: cy,
        x2: tx.toFixed(2),
        y2: ty.toFixed(2),
        stroke: '#0f766e',
        'stroke-width': 1.8,
        'stroke-dasharray': '4 3',
        'marker-end': 'url(#arr-weight)',
      }));
      const lx = cx + wv[0] * (wScale + 18);
      const ly = cy - wv[1] * (wScale + 18);
      const t = svgEl('text', {
        x: lx.toFixed(2),
        y: ly.toFixed(2),
        'text-anchor': 'middle',
        'dominant-baseline': 'central',
        'font-family': 'Iowan Old Style, Georgia, serif',
        'font-style': 'italic',
        'font-size': 12.5,
        fill: '#0f766e',
        'font-weight': 600,
      });
      t.textContent = i === 0 ? 'ω₁' : 'ω₂';
      weightGroup.appendChild(t);
    }
    svg.appendChild(weightGroup);
  }

  // 4. Orbit of rho (optional)
  if (state.showOrbit) {
    const orbitGroup = svgEl('g', { 'pointer-events': 'none' });
    const rhoLen = norm2(system.rhoEuclid);
    const oScale = 104 / rhoLen;

    // Subtle polygon connecting adjacent chambers
    const pts = [];
    for (let k = 0; k < system.size; k++) {
      const p = system.weightEuclid[k];
      pts.push({ k, p, ang: Math.atan2(p[1], p[0]) });
    }
    pts.sort((a, b) => a.ang - b.ang);
    const polyPts = pts
      .map((item) => `${(cx + item.p[0] * oScale).toFixed(2)},${(cy - item.p[1] * oScale).toFixed(2)}`)
      .join(' ');
    orbitGroup.appendChild(svgEl('polygon', {
      points: polyPts,
      fill: 'none',
      stroke: '#94a3b8',
      'stroke-width': 1,
      'stroke-dasharray': '2 3',
    }));

    // Segment from C_0 point to selected w(rho)
    if (selected !== 0) {
      const p0 = system.weightEuclid[0];
      const ps = system.weightEuclid[selected];
      orbitGroup.appendChild(svgEl('line', {
        x1: (cx + p0[0] * oScale).toFixed(2),
        y1: (cy - p0[1] * oScale).toFixed(2),
        x2: (cx + ps[0] * oScale).toFixed(2),
        y2: (cy - ps[1] * oScale).toFixed(2),
        stroke: '#b45309',
        'stroke-width': 1.4,
        'stroke-opacity': 0.7,
      }));
    }

    for (let k = 0; k < system.size; k++) {
      const p = system.weightEuclid[k];
      const px = cx + p[0] * oScale;
      const py = cy - p[1] * oScale;
      const isSel = k === selected;
      const isFund = k === 0;
      orbitGroup.appendChild(svgEl('circle', {
        cx: px.toFixed(2),
        cy: py.toFixed(2),
        r: isSel ? 5.5 : isFund ? 4.5 : 2.8,
        fill: isSel ? '#b45309' : isFund ? '#1d4e89' : '#64748b',
        stroke: '#ffffff',
        'stroke-width': isSel || isFund ? 1.5 : 0.8,
        'pointer-events': 'none',
      }));
    }
    svg.appendChild(orbitGroup);
  }

  // 5. Root arrows (optional)
  if (state.showRoots) {
    const rootGroup = svgEl('g');
    for (const b of system.positiveRoots) {
      const rx = b.euclid[0] * rootScale;
      const ry = b.euclid[1] * rootScale;

      // Negative root -beta (fainter)
      rootGroup.appendChild(svgEl('line', {
        x1: cx,
        y1: cy,
        x2: (cx - rx).toFixed(2),
        y2: (cy + ry).toFixed(2),
        stroke: '#94a3b8',
        'stroke-width': 1.2,
        'stroke-opacity': 0.65,
        'marker-end': 'url(#arr-neg)',
        'pointer-events': 'none',
      }));

      // Positive root +beta
      let color = '#334155';
      let marker = 'url(#arr-pos-long)';
      let width = 1.9;
      if (b.isSimple) {
        color = '#1d4e89';
        marker = 'url(#arr-simple)';
        width = 2.6;
      } else if (b.hasMultipleLengths && !b.isLong) {
        color = '#b45309';
        marker = 'url(#arr-pos-short)';
        width = 2.0;
      }

      rootGroup.appendChild(svgEl('line', {
        x1: cx,
        y1: cy,
        x2: (cx + rx).toFixed(2),
        y2: (cy - ry).toFixed(2),
        stroke: color,
        'stroke-width': width,
        'marker-end': marker,
        'pointer-events': 'none',
      }));

      // Label simple roots prominently and other positive roots subtly
      const rLen = norm2(b.euclid);
      const off = b.isSimple ? 18 : 15;
      const lx = cx + rx + (b.euclid[0] / rLen) * off;
      const ly = cy - ry - (b.euclid[1] / rLen) * off;
      const lbl = svgEl('text', {
        x: lx.toFixed(2),
        y: ly.toFixed(2),
        'text-anchor': 'middle',
        'dominant-baseline': 'central',
        'font-family': 'JetBrains Mono, ui-monospace, monospace',
        'font-size': b.isSimple ? 11.5 : 9.2,
        'font-weight': b.isSimple ? 700 : 400,
        fill: color,
        'pointer-events': 'none',
      });
      lbl.textContent = b.label;
      rootGroup.appendChild(lbl);
    }
    svg.appendChild(rootGroup);
  }

  // 6. Chamber labels
  if (state.showLabels) {
    const lblGroup = svgEl('g');
    const lblR = chamberR - 26;
    for (let k = 0; k < system.size; k++) {
      const v1 = system.applyEuclid(k, w1);
      const v2 = system.applyEuclid(k, w2);
      const { mid } = shortestArcAngles(v1, v2);
      const lx = cx + lblR * Math.cos(mid);
      const ly = cy - lblR * Math.sin(mid);
      const isSelected = k === selected;
      const isFund = k === 0;
      const text = svgEl('text', {
        x: lx.toFixed(2),
        y: ly.toFixed(2),
        class: 'chamber-label',
        fill: isSelected ? '#92400e' : isFund ? '#1d4e89' : '#525d6b',
        'font-weight': isSelected || isFund ? 700 : 500,
      });
      text.textContent = formatWordCompact(system.words[k]);
      lblGroup.appendChild(text);
    }
    svg.appendChild(lblGroup);
  }

  // Origin dot
  svg.appendChild(svgEl('circle', {
    cx,
    cy,
    r: 3,
    fill: '#1c2430',
    'pointer-events': 'none',
  }));

  container.appendChild(svg);
}

// ---------------------------------------------------------------------------
// 3D Rotatable Canvas Renderer for A3 (24-vertex Permutohedron)
// ---------------------------------------------------------------------------

export function createA3CanvasView(container, system, getState, callbacks) {
  container.replaceChildren();
  const canvas = document.createElement('canvas');
  canvas.setAttribute('role', 'img');
  canvas.setAttribute('aria-label', 'A3 permutohedron and root system 3D projection');
  container.appendChild(canvas);

  let yaw = 0.68;
  let pitch = 0.42;
  let dragging = false;
  let moved = false;
  let startX = 0;
  let startY = 0;
  let lastX = 0;
  let lastY = 0;
  let lastCssW = 680;
  let lastCssH = 500;
  let projectedVerts = [];

  function rotateVec(v) {
    const cy = Math.cos(yaw);
    const sy = Math.sin(yaw);
    const cp = Math.cos(pitch);
    const sp = Math.sin(pitch);
    // Rotate around Y (yaw)
    const x1 = v[0] * cy + v[2] * sy;
    const z1 = -v[0] * sy + v[2] * cy;
    const y1 = v[1];
    // Rotate around X (pitch)
    const y2 = y1 * cp - z1 * sp;
    const z2 = y1 * sp + z1 * cp;
    return [x1, y2, z2];
  }

  function project(v3, cx, cy, scale) {
    const dist = 6.2;
    const perspective = dist / (dist - v3[2]);
    return {
      x: cx + v3[0] * scale * perspective,
      y: cy - v3[1] * scale * perspective,
      z: v3[2],
      p: perspective,
    };
  }

  // Precompute normalized orbit vertices of rho in R^3
  let maxVertNorm = 0;
  for (const v of system.weightEuclid) {
    maxVertNorm = Math.max(maxVertNorm, Math.hypot(v[0], v[1], v[2]));
  }
  const verts = system.weightEuclid.map((v) => [
    v[0] / maxVertNorm,
    v[1] / maxVertNorm,
    v[2] / maxVertNorm,
  ]);

  // Precompute Cayley edges (right action w -> w * s_p)
  const edges = [];
  const edgeColors = ['#1d4e89', '#0f766e', '#b45309'];
  for (let k = 0; k < system.size; k++) {
    for (let p = 0; p < system.rank; p++) {
      const u = system.right[p][k];
      if (u > k) edges.push({ a: k, b: u, p, color: edgeColors[p] });
    }
  }

  function draw() {
    const rect = canvas.getBoundingClientRect();
    const cssW = Math.max(1, Math.round(rect.width || container.clientWidth || 680));
    const cssH = Math.max(1, Math.round(rect.height || 500));
    lastCssW = cssW;
    lastCssH = cssH;
    const dpr = Math.max(1, window.devicePixelRatio || 1);
    if (canvas.width !== cssW * dpr || canvas.height !== cssH * dpr) {
      canvas.width = cssW * dpr;
      canvas.height = cssH * dpr;
    }

    const ctx = canvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, cssW, cssH);
    ctx.fillStyle = '#fdfcfa';
    ctx.fillRect(0, 0, cssW, cssH);

    const cx = cssW / 2;
    const cy = cssH / 2;
    const scale = Math.min(cssW, cssH) * 0.34;
    const state = getState();
    const selected = state.selected;
    const hovered = state.hovered;
    const invSet = new Set(system.inversions[selected].map((b) => b.index));

    // Optional reflection planes (simple or separating planes in N(w))
    if (state.showPlanes) {
      const planeRadius = 1.18;
      for (const b of system.positiveRoots) {
        const isSep = invSet.has(b.index);
        if (!b.isSimple && !isSep) continue;
        // Orthonormal basis {u, v} orthogonal to b.euclid
        const nLen = Math.hypot(b.euclid[0], b.euclid[1], b.euclid[2]);
        const n = [b.euclid[0] / nLen, b.euclid[1] / nLen, b.euclid[2] / nLen];
        const tmp = Math.abs(n[0]) < 0.8 ? [1, 0, 0] : [0, 1, 0];
        const ux = tmp[1] * n[2] - tmp[2] * n[1];
        const uy = tmp[2] * n[0] - tmp[0] * n[2];
        const uz = tmp[0] * n[1] - tmp[1] * n[0];
        const uLen = Math.hypot(ux, uy, uz);
        const u = [ux / uLen, uy / uLen, uz / uLen];
        const v = [
          n[1] * u[2] - n[2] * u[1],
          n[2] * u[0] - n[0] * u[2],
          n[0] * u[1] - n[1] * u[0],
        ];
        ctx.beginPath();
        const segs = 48;
        for (let i = 0; i <= segs; i++) {
          const th = (i / segs) * Math.PI * 2;
          const pt3 = [
            planeRadius * (u[0] * Math.cos(th) + v[0] * Math.sin(th)),
            planeRadius * (u[1] * Math.cos(th) + v[1] * Math.sin(th)),
            planeRadius * (u[2] * Math.cos(th) + v[2] * Math.sin(th)),
          ];
          const pr = project(rotateVec(pt3), cx, cy, scale);
          if (i === 0) ctx.moveTo(pr.x, pr.y);
          else ctx.lineTo(pr.x, pr.y);
        }
        ctx.closePath();
        ctx.fillStyle = isSep ? 'rgba(15, 118, 110, 0.08)' : 'rgba(29, 78, 137, 0.04)';
        ctx.fill();
        ctx.strokeStyle = isSep ? 'rgba(15, 118, 110, 0.55)' : 'rgba(29, 78, 137, 0.28)';
        ctx.lineWidth = isSep ? 1.4 : 0.9;
        ctx.setLineDash(isSep ? [5, 4] : []);
        ctx.stroke();
        ctx.setLineDash([]);
      }
    }

    // Project vertices
    projectedVerts = verts.map((v, k) => {
      const r3 = rotateVec(v);
      return { k, ...project(r3, cx, cy, scale) };
    });

    // Draw edges sorted back-to-front
    const sortedEdges = edges
      .map((e) => ({ ...e, z: (projectedVerts[e.a].z + projectedVerts[e.b].z) / 2 }))
      .sort((a, b) => a.z - b.z);

    for (const e of sortedEdges) {
      const pa = projectedVerts[e.a];
      const pb = projectedVerts[e.b];
      const touchSel = e.a === selected || e.b === selected;
      const depthAlpha = 0.28 + 0.52 * ((e.z + 1) / 2);
      ctx.beginPath();
      ctx.moveTo(pa.x, pa.y);
      ctx.lineTo(pb.x, pb.y);
      ctx.strokeStyle = touchSel ? '#b45309' : e.color;
      ctx.globalAlpha = touchSel ? 0.95 : depthAlpha * 0.72;
      ctx.lineWidth = touchSel ? 2.4 : 1.25;
      ctx.stroke();
    }
    ctx.globalAlpha = 1;

    // Optional roots drawn from origin
    if (state.showRoots) {
      const rLen = Math.hypot(...system.positiveRoots[0].euclid);
      const rootRadius = 0.68;
      const o = project([0, 0, 0], cx, cy, scale);
      for (const b of system.positiveRoots) {
        const d3 = b.euclid.map((x) => (x / rLen) * rootRadius);
        const pPos = project(rotateVec(d3), cx, cy, scale);
        const pNeg = project(rotateVec(d3.map((x) => -x)), cx, cy, scale);
        ctx.beginPath();
        ctx.moveTo(o.x, o.y);
        ctx.lineTo(pNeg.x, pNeg.y);
        ctx.strokeStyle = 'rgba(148, 163, 184, 0.5)';
        ctx.lineWidth = 1;
        ctx.stroke();

        const col = b.isSimple ? '#1d4e89' : '#475569';
        ctx.beginPath();
        ctx.moveTo(o.x, o.y);
        ctx.lineTo(pPos.x, pPos.y);
        ctx.strokeStyle = col;
        ctx.lineWidth = b.isSimple ? 2.1 : 1.3;
        ctx.stroke();

        ctx.beginPath();
        ctx.arc(pPos.x, pPos.y, b.isSimple ? 3.2 : 2.1, 0, Math.PI * 2);
        ctx.fillStyle = col;
        ctx.fill();

        if (b.isSimple) {
          ctx.font = 'bold 11px JetBrains Mono, ui-monospace, monospace';
          ctx.fillStyle = '#1d4e89';
          ctx.textAlign = 'center';
          ctx.textBaseline = 'middle';
          ctx.fillText(b.label, pPos.x + (pPos.x - o.x) * 0.16, pPos.y + (pPos.y - o.y) * 0.16);
        }
      }
    }

    // Draw line from e to selected w
    if (selected !== 0) {
      const p0 = projectedVerts[0];
      const ps = projectedVerts[selected];
      ctx.beginPath();
      ctx.moveTo(p0.x, p0.y);
      ctx.lineTo(ps.x, ps.y);
      ctx.strokeStyle = 'rgba(180, 83, 9, 0.5)';
      ctx.lineWidth = 1.4;
      ctx.setLineDash([4, 3]);
      ctx.stroke();
      ctx.setLineDash([]);
    }

    // Draw vertices sorted back-to-front
    const sortedVerts = projectedVerts.slice().sort((a, b) => a.z - b.z);
    for (const v of sortedVerts) {
      const isSel = v.k === selected;
      const isFund = v.k === 0;
      const isHov = v.k === hovered;
      const r = isSel ? 7.5 : isHov ? 6.5 : isFund ? 6.0 : 3.8 + 1.2 * ((v.z + 1) / 2);

      ctx.beginPath();
      ctx.arc(v.x, v.y, r, 0, Math.PI * 2);
      ctx.fillStyle = isSel
        ? '#b45309'
        : isFund
          ? '#1d4e89'
          : isHov
            ? '#0f766e'
            : v.z > 0
              ? '#334155'
              : '#94a3b8';
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = isSel || isFund || isHov ? 1.8 : 1.0;
      ctx.stroke();

      if (state.showLabels && (isSel || isFund || isHov || v.z > -0.25)) {
        const lbl = formatWordCompact(system.words[v.k]);
        ctx.font = `${isSel || isFund ? 'bold ' : ''}10.5px JetBrains Mono, ui-monospace, monospace`;
        ctx.fillStyle = isSel ? '#92400e' : isFund ? '#1d4e89' : '#334155';
        ctx.textAlign = 'center';
        ctx.textBaseline = 'bottom';
        ctx.fillText(lbl, v.x, v.y - r - 3);
      }
    }

    // Small generator edge key in bottom-left
    ctx.font = '11px JetBrains Mono, ui-monospace, monospace';
    ctx.textAlign = 'left';
    ctx.textBaseline = 'bottom';
    const keys = [
      { label: 'w·s₁', color: edgeColors[0] },
      { label: 'w·s₂', color: edgeColors[1] },
      { label: 'w·s₃', color: edgeColors[2] },
    ];
    let kx = 14;
    for (const item of keys) {
      ctx.strokeStyle = item.color;
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      ctx.moveTo(kx, cssH - 15);
      ctx.lineTo(kx + 18, cssH - 15);
      ctx.stroke();
      ctx.fillStyle = '#525d6b';
      ctx.fillText(item.label, kx + 23, cssH - 10);
      kx += 66;
    }
  }

  function findVertex(clientX, clientY) {
    const rect = canvas.getBoundingClientRect();
    const scaleX = rect.width > 0 ? lastCssW / rect.width : 1;
    const scaleY = rect.height > 0 ? lastCssH / rect.height : 1;
    const mx = (clientX - rect.left) * scaleX;
    const my = (clientY - rect.top) * scaleY;
    let best = null;
    let bestScore = Infinity;
    for (const v of projectedVerts) {
      const d = Math.hypot(v.x - mx, v.y - my);
      if (d <= 18) {
        // Tie-break slightly toward front-most vertex
        const score = d - v.z * 2.5;
        if (score < bestScore) {
          bestScore = score;
          best = v.k;
        }
      }
    }
    return best;
  }

  canvas.addEventListener('pointerdown', (ev) => {
    dragging = true;
    moved = false;
    startX = ev.clientX;
    startY = ev.clientY;
    lastX = ev.clientX;
    lastY = ev.clientY;
    canvas.setPointerCapture(ev.pointerId);
  });

  canvas.addEventListener('pointermove', (ev) => {
    if (dragging) {
      const dx = ev.clientX - lastX;
      const dy = ev.clientY - lastY;
      if (Math.hypot(ev.clientX - startX, ev.clientY - startY) > 4) moved = true;
      yaw += dx * 0.008;
      pitch = Math.max(-1.42, Math.min(1.42, pitch + dy * 0.008));
      lastX = ev.clientX;
      lastY = ev.clientY;
      draw();
    } else {
      const hit = findVertex(ev.clientX, ev.clientY);
      if (hit !== getState().hovered) callbacks.onHover(hit);
    }
  });

  canvas.addEventListener('pointerup', (ev) => {
    if (!moved) {
      const hit = findVertex(ev.clientX, ev.clientY);
      if (hit !== null) callbacks.onSelect(hit);
    }
    dragging = false;
    canvas.releasePointerCapture(ev.pointerId);
  });

  canvas.addEventListener('pointerleave', () => {
    dragging = false;
    if (getState().hovered !== null) callbacks.onHover(null);
  });

  const resizeObserver = new ResizeObserver(() => draw());
  resizeObserver.observe(container);

  draw();

  return {
    redraw: draw,
    resetView() {
      yaw = 0.68;
      pitch = 0.42;
      draw();
    },
    destroy() {
      resizeObserver.disconnect();
    },
  };
}
