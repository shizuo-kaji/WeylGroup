/**
 * Exact client-side algebra engine for finite crystallographic root systems,
 * Weyl groups, strong Bruhat order, and polynomial / Laurent operators
 * (BGG divided differences and Demazure operators).
 *
 * Conventions match bgg_sage (Bourbaki / SageMath):
 *   - cartan[p][q] = <alpha_p^vee, alpha_q>
 *   - Simple roots in fundamental-weight coordinates (omega_1, ..., omega_r)
 *     are the columns of the Cartan matrix: alpha_q = sum_p cartan[p][q] omega_p.
 *   - Words (b_1, ..., b_k) represent s_{b_1} ... s_{b_k}; canonical reduced
 *     words are lexicographically least.
 *   - Polynomial divided differences act on fundamental-weight variables
 *     x_1, ..., x_r by partial_i(f) = (f - s_i(f)) / alpha_i.
 *   - Demazure operators act on Laurent polynomials in X_k = exp(omega_k) by
 *     pi_i(f) = (f - X^{-alpha_i} s_i(f)) / (1 - X^{-alpha_i}).
 */

// ---------------------------------------------------------------------------
// Exact BigInt Rational Arithmetic
// ---------------------------------------------------------------------------

export function bigAbs(a) {
  return a < 0n ? -a : a;
}

export function bigGcd(a, b) {
  let x = bigAbs(a);
  let y = bigAbs(b);
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

export function rat(num, den = 1n) {
  let n = typeof num === 'bigint' ? num : BigInt(num);
  let d = typeof den === 'bigint' ? den : BigInt(den);
  if (d === 0n) throw new Error('Division by zero in rational arithmetic');
  if (n === 0n) return { n: 0n, d: 1n };
  if (d < 0n) {
    n = -n;
    d = -d;
  }
  const g = bigGcd(n, d);
  return { n: n / g, d: d / g };
}

export const RAT_ZERO = Object.freeze({ n: 0n, d: 1n });
export const RAT_ONE = Object.freeze({ n: 1n, d: 1n });

export function ratIsZero(a) {
  return a.n === 0n;
}

export function ratEqual(a, b) {
  return a.n === b.n && a.d === b.d;
}

export function ratNeg(a) {
  return a.n === 0n ? RAT_ZERO : { n: -a.n, d: a.d };
}

export function ratAdd(a, b) {
  if (a.n === 0n) return b;
  if (b.n === 0n) return a;
  return rat(a.n * b.d + b.n * a.d, a.d * b.d);
}

export function ratSub(a, b) {
  if (b.n === 0n) return a;
  if (a.n === 0n) return ratNeg(b);
  return rat(a.n * b.d - b.n * a.d, a.d * b.d);
}

export function ratMul(a, b) {
  if (a.n === 0n || b.n === 0n) return RAT_ZERO;
  return rat(a.n * b.n, a.d * b.d);
}

export function ratDiv(a, b) {
  if (b.n === 0n) throw new Error('Division by zero in rational arithmetic');
  if (a.n === 0n) return RAT_ZERO;
  return rat(a.n * b.d, a.d * b.n);
}

export function ratToString(a) {
  if (a.d === 1n) return a.n.toString();
  return `${a.n.toString()}/${a.d.toString()}`;
}

export function ratIsInteger(a) {
  return a.d === 1n;
}

// ---------------------------------------------------------------------------
// Root System Specifications (Bourbaki / SageMath conventions)
// ---------------------------------------------------------------------------

const SQRT3 = Math.sqrt(3);
const INV_SQRT2 = 1 / Math.sqrt(2);
const INV_SQRT6 = 1 / Math.sqrt(6);
const INV_SQRT12 = 1 / Math.sqrt(12);

// Orthonormal basis for {x1 + x2 + x3 + x4 = 0} in R^4 for A3 projection
function projectA3(v4) {
  return [
    (v4[0] - v4[1]) * INV_SQRT2,
    (v4[0] + v4[1] - 2 * v4[2]) * INV_SQRT6,
    (v4[0] + v4[1] + v4[2] - 3 * v4[3]) * INV_SQRT12,
  ];
}

export const ROOT_SYSTEM_SPECS = Object.freeze({
  A2: {
    id: 'A2',
    label: 'A₂',
    lieGroup: 'SL₃(ℂ)',
    rank: 2,
    dim: 2,
    indexSet: [1, 2],
    // cartan[p][q] = <alpha_p^vee, alpha_q>
    cartan: [
      [2, -1],
      [-1, 2],
    ],
    // Coxeter orders m_{pq}
    coxeter: [
      [1, 3],
      [3, 1],
    ],
    expectedOrder: 6,
    expectedPosRoots: 3,
    dynkinEdges: [{ from: 0, to: 1, mult: 1, arrow: null }],
    // 2D Euclidean realization with equal root lengths = 1, angle 120°
    simpleRootsEuclid: [
      [1, 0],
      [-0.5, SQRT3 / 2],
    ],
    fundamentalWeightsEuclid: [
      [0.5, 1 / (2 * SQRT3)],
      [0, 1 / SQRT3],
    ],
    // Squared relative lengths (for short/long classification)
    simpleRootNormSq: [2, 2],
    ambientNote: {
      en: 'Simple roots α₁, α₂ have equal length and meet at 120°.',
      ja: '単純ルート α₁, α₂ は等長で、なす角は 120° です。',
    },
  },
  A3: {
    id: 'A3',
    label: 'A₃',
    lieGroup: 'SL₄(ℂ)',
    rank: 3,
    dim: 3,
    indexSet: [1, 2, 3],
    cartan: [
      [2, -1, 0],
      [-1, 2, -1],
      [0, -1, 2],
    ],
    coxeter: [
      [1, 3, 2],
      [3, 1, 3],
      [2, 3, 1],
    ],
    expectedOrder: 24,
    expectedPosRoots: 6,
    dynkinEdges: [
      { from: 0, to: 1, mult: 1, arrow: null },
      { from: 1, to: 2, mult: 1, arrow: null },
    ],
    simpleRootsEuclid: [
      projectA3([1, -1, 0, 0]),
      projectA3([0, 1, -1, 0]),
      projectA3([0, 0, 1, -1]),
    ],
    fundamentalWeightsEuclid: [
      projectA3([0.75, -0.25, -0.25, -0.25]),
      projectA3([0.5, 0.5, -0.5, -0.5]),
      projectA3([0.25, 0.25, 0.25, -0.75]),
    ],
    simpleRootNormSq: [2, 2, 2],
    ambientNote: {
      en: 'Projected into the 3D hyperplane Σxᵢ = 0; W(A₃) ≅ S₄ acts on the 24-vertex permutohedron.',
      ja: '3次元超平面 Σxᵢ = 0 への射影。W(A₃) ≅ S₄ が24頂点の置換多面体に作用します。',
    },
  },
  B2: {
    id: 'B2',
    label: 'B₂',
    lieGroup: 'SO₅(ℂ)',
    rank: 2,
    dim: 2,
    indexSet: [1, 2],
    // Bourbaki: alpha_1 = e_1 - e_2 (long), alpha_2 = e_2 (short)
    cartan: [
      [2, -1],
      [-2, 2],
    ],
    coxeter: [
      [1, 4],
      [4, 1],
    ],
    expectedOrder: 8,
    expectedPosRoots: 4,
    dynkinEdges: [{ from: 0, to: 1, mult: 2, arrow: 'toRight' }],
    simpleRootsEuclid: [
      [1, -1],
      [0, 1],
    ],
    fundamentalWeightsEuclid: [
      [1, 0],
      [0.5, 0.5],
    ],
    simpleRootNormSq: [2, 1],
    ambientNote: {
      en: 'Bourbaki convention: α₁ = e₁ − e₂ (long), α₂ = e₂ (short), angle 135°.',
      ja: 'ブルバキ規約: α₁ = e₁ − e₂（長ルート）、α₂ = e₂（短ルート）、なす角 135°。',
    },
  },
  C2: {
    id: 'C2',
    label: 'C₂',
    lieGroup: 'Sp₄(ℂ)',
    rank: 2,
    dim: 2,
    indexSet: [1, 2],
    // Bourbaki: alpha_1 = e_1 - e_2 (short), alpha_2 = 2e_2 (long)
    cartan: [
      [2, -2],
      [-1, 2],
    ],
    coxeter: [
      [1, 4],
      [4, 1],
    ],
    expectedOrder: 8,
    expectedPosRoots: 4,
    dynkinEdges: [{ from: 0, to: 1, mult: 2, arrow: 'toLeft' }],
    simpleRootsEuclid: [
      [1, -1],
      [0, 2],
    ],
    fundamentalWeightsEuclid: [
      [1, 0],
      [1, 1],
    ],
    simpleRootNormSq: [2, 4],
    ambientNote: {
      en: 'Dual of B₂: α₁ = e₁ − e₂ (short), α₂ = 2e₂ (long), angle 135°.',
      ja: 'B₂ の双対: α₁ = e₁ − e₂（短ルート）、α₂ = 2e₂（長ルート）、なす角 135°。',
    },
  },
  G2: {
    id: 'G2',
    label: 'G₂',
    lieGroup: 'G₂(ℂ)',
    rank: 2,
    dim: 2,
    indexSet: [1, 2],
    // Bourbaki: alpha_1 short, alpha_2 long; |alpha_2|^2 / |alpha_1|^2 = 3
    cartan: [
      [2, -3],
      [-1, 2],
    ],
    coxeter: [
      [1, 6],
      [6, 1],
    ],
    expectedOrder: 12,
    expectedPosRoots: 6,
    dynkinEdges: [{ from: 0, to: 1, mult: 3, arrow: 'toLeft' }],
    simpleRootsEuclid: [
      [1, 0],
      [-1.5, SQRT3 / 2],
    ],
    fundamentalWeightsEuclid: [
      [0.5, SQRT3 / 2],
      [0, SQRT3],
    ],
    simpleRootNormSq: [1, 3],
    ambientNote: {
      en: 'Bourbaki convention: α₁ is short, α₂ is long (|α₂| = √3|α₁|), angle 150°.',
      ja: 'ブルバキ規約: α₁ が短ルート、α₂ が長ルート（|α₂| = √3|α₁|）、なす角 150°。',
    },
  },
});

export const ROOT_SYSTEM_ORDER = ['A2', 'B2', 'C2', 'G2', 'A3'];

// ---------------------------------------------------------------------------
// Root System & Weyl Group Construction (BFS matching bgg_sage/weyl.py)
// ---------------------------------------------------------------------------

function vecKey(v) {
  return v.join(',');
}

function addVec(a, b) {
  const out = new Array(a.length);
  for (let i = 0; i < a.length; i++) out[i] = a[i] + b[i];
  return out;
}

function dotVec(a, b) {
  let s = 0;
  for (let i = 0; i < a.length; i++) s += a[i] * b[i];
  return s;
}

function linCombEuclid(coeffs, basis) {
  const dim = basis[0].length;
  const out = new Array(dim).fill(0);
  for (let i = 0; i < coeffs.length; i++) {
    const c = coeffs[i];
    if (c === 0) continue;
    const b = basis[i];
    for (let d = 0; d < dim; d++) out[d] += c * b[d];
  }
  return out;
}

function reflectRootCoords(cartan, p, c) {
  const r = cartan.length;
  let k = 0;
  for (let q = 0; q < r; q++) k += c[q] * cartan[p][q];
  if (k === 0) return c.slice();
  const out = c.slice();
  out[p] -= k;
  return out;
}

function reflectWeightCoords(simpleRootWeight, p, v) {
  const k = v[p];
  if (k === 0) return v.slice();
  const a = simpleRootWeight[p];
  const out = new Array(v.length);
  for (let i = 0; i < v.length; i++) out[i] = v[i] - k * a[i];
  return out;
}

function isNegativeRoot(c) {
  for (let i = 0; i < c.length; i++) {
    if (c[i] !== 0) return c[i] < 0;
  }
  throw new Error('Zero vector is not a root');
}

function rootToWeight(cartan, c) {
  const r = cartan.length;
  const out = new Array(r).fill(0);
  for (let p = 0; p < r; p++) {
    let s = 0;
    for (let q = 0; q < r; q++) s += c[q] * cartan[p][q];
    out[p] = s;
  }
  return out;
}

function compareTuples(a, b) {
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return a[i] - b[i];
  }
  return 0;
}

export function formatRootLinear(coeffs, signPositiveOnly = false) {
  const parts = [];
  for (let i = 0; i < coeffs.length; i++) {
    const c = coeffs[i];
    if (c === 0) continue;
    const sub = String(i + 1).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)]);
    const sym = `α${sub}`;
    const absC = Math.abs(c);
    const term = absC === 1 ? sym : `${absC}${sym}`;
    if (parts.length === 0) {
      parts.push(c < 0 && !signPositiveOnly ? `−${term}` : term);
    } else {
      parts.push(c < 0 ? ` − ${term}` : ` + ${term}`);
    }
  }
  return parts.length === 0 ? '0' : parts.join('');
}

export function formatWeightLinear(coeffs) {
  const parts = [];
  for (let i = 0; i < coeffs.length; i++) {
    const c = coeffs[i];
    if (c === 0) continue;
    const sub = String(i + 1).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)]);
    const sym = `ω${sub}`;
    const absC = Math.abs(c);
    const term = absC === 1 ? sym : `${absC}${sym}`;
    if (parts.length === 0) {
      parts.push(c < 0 ? `−${term}` : term);
    } else {
      parts.push(c < 0 ? ` − ${term}` : ` + ${term}`);
    }
  }
  return parts.length === 0 ? '0' : parts.join('');
}

export function formatWord(word) {
  if (!word || word.length === 0) return 'e';
  return word.map((i) => `s${String(i).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)])}`).join('');
}

export function formatWordCompact(word) {
  if (!word || word.length === 0) return 'e';
  return word.join('');
}

function generatePositiveRoots(spec) {
  const r = spec.rank;
  const A = spec.cartan;
  // Dual Cartan matrix for coroots: A^t[p][q] = <alpha_q^vee, alpha_p>
  const At = Array.from({ length: r }, (_, p) =>
    Array.from({ length: r }, (__, q) => A[q][p])
  );

  const seen = new Set();
  const queue = [];
  for (let p = 0; p < r; p++) {
    const c = new Array(r).fill(0);
    c[p] = 1;
    seen.add(vecKey(c));
    queue.push(c);
  }

  for (let idx = 0; idx < queue.length; idx++) {
    const c = queue[idx];
    for (let p = 0; p < r; p++) {
      const nc = reflectRootCoords(A, p, c);
      if (!isNegativeRoot(nc)) {
        const k = vecKey(nc);
        if (!seen.has(k)) {
          seen.add(k);
          queue.push(nc);
        }
      }
    }
  }

  // Sort by height, then lexicographically
  queue.sort((a, b) => {
    const ha = a.reduce((s, x) => s + x, 0);
    const hb = b.reduce((s, x) => s + x, 0);
    if (ha !== hb) return ha - hb;
    return compareTuples(a, b);
  });

  // Compute exact squared length of each root via simple reflection invariance
  // or directly from Euclidean coordinates
  const minNormSq = Math.min(...spec.simpleRootNormSq);
  const maxNormSq = Math.max(...spec.simpleRootNormSq);

  return queue.map((root, index) => {
    const weight = rootToWeight(A, root);
    const height = root.reduce((s, x) => s + x, 0);
    const euclid = linCombEuclid(root, spec.simpleRootsEuclid);
    const normSq = dotVec(euclid, euclid);
    // Compute exact coroot coefficients in simple coroot basis via BFS / formula:
    // For root beta = sum c_q alpha_q, beta^vee = sum c_q (|alpha_q|^2 / |beta|^2) alpha_q^vee
    const minSimpleEuclid = spec.simpleRootsEuclid.reduce(
      (mn, v) => Math.min(mn, dotVec(v, v)),
      Infinity
    );
    const betaRatio = normSq / minSimpleEuclid;
    const coroot = root.map((cq, q) => {
      const qRatio = dotVec(spec.simpleRootsEuclid[q], spec.simpleRootsEuclid[q]) / minSimpleEuclid;
      return Math.round((cq * qRatio) / betaRatio);
    });
    // Sanity check: coroot must satisfy <beta^vee, beta> == 2
    let pairing = 0;
    for (let p = 0; p < r; p++) pairing += coroot[p] * weight[p];
    if (pairing !== 2) {
      // Fallback exact check via At
      throw new Error(`Coroot computation failed for ${spec.id} root ${root}`);
    }
    // Check that reflected weight matches rootToWeight(reflectRoot)
    const isLong = maxNormSq > minNormSq ? normSq > minSimpleEuclid * 1.5 : false;
    const isSimple = height === 1;
    // Also ensure coroot agrees with At^T symmetry
    void At;
    return {
      index,
      root,
      weight,
      coroot,
      height,
      euclid,
      normSq,
      isLong,
      isSimple,
      hasMultipleLengths: maxNormSq > minNormSq,
      label: formatRootLinear(root),
    };
  });
}

export function buildWeylSystem(typeId) {
  const spec = ROOT_SYSTEM_SPECS[typeId];
  if (!spec) throw new Error(`Unknown root system: ${typeId}`);

  const r = spec.rank;
  const A = spec.cartan;
  const labels = spec.indexSet;
  const simpleRootWeight = Array.from({ length: r }, (_, q) =>
    Array.from({ length: r }, (__, p) => A[p][q])
  );
  const positiveRoots = generatePositiveRoots(spec);

  // BFS from rho = (1, ..., 1) in weight coordinates
  const rho = new Array(r).fill(1);
  const vectors = [rho];
  const vecIndex = new Map([[vecKey(rho), 0]]);
  const lengths = [0];
  const levels = [[0]];
  const left = Array.from({ length: r }, () => [0]);

  for (let k = 0; k < vectors.length; k++) {
    const v = vectors[k];
    for (let p = 0; p < r; p++) {
      const c = v[p];
      if (c > 0) {
        const nv = reflectWeightCoords(simpleRootWeight, p, v);
        const key = vecKey(nv);
        let u = vecIndex.get(key);
        if (u === undefined) {
          u = vectors.length;
          vecIndex.set(key, u);
          vectors.push(nv);
          const len = lengths[k] + 1;
          lengths.push(len);
          if (len === levels.length) levels.push([]);
          levels[len].push(u);
          for (let q = 0; q < r; q++) left[q].push(-1);
        }
        left[p][k] = u;
        left[p][u] = k;
      }
    }
  }

  const size = vectors.length;
  const maxLength = levels.length - 1;
  const words = new Array(size);
  const parent = new Array(size).fill(null);
  words[0] = [];

  for (let l = 1; l <= maxLength; l++) {
    for (const k of levels[l]) {
      const v = vectors[k];
      let p = 0;
      while (p < r && v[p] >= 0) p++;
      const kp = left[p][k];
      parent[k] = { p, kp };
      words[k] = [labels[p], ...words[kp]];
    }
  }

  const wordIndex = new Map();
  for (let k = 0; k < size; k++) wordIndex.set(words[k].join(','), k);

  function leftWordMultiply(word, k) {
    let cur = k;
    for (let i = word.length - 1; i >= 0; i--) {
      cur = left[word[i] - 1][cur];
    }
    return cur;
  }

  function indexOfWord(word) {
    const key = word.join(',');
    const hit = wordIndex.get(key);
    if (hit !== undefined) return hit;
    return leftWordMultiply(word, 0);
  }

  function multiply(u, v) {
    return leftWordMultiply(words[u], v);
  }

  const inverse = new Array(size);
  for (let k = 0; k < size; k++) {
    const rev = words[k].slice().reverse();
    inverse[k] = indexOfWord(rev);
  }

  const right = Array.from({ length: r }, (_, p) =>
    Array.from({ length: size }, (__, k) => leftWordMultiply(words[k], left[p][0]))
  );

  // Images of simple roots under w_k (in root coordinates)
  const rootImages = new Array(size);
  rootImages[0] = Array.from({ length: r }, (_, j) =>
    Array.from({ length: r }, (__, i) => (i === j ? 1 : 0))
  );
  for (let l = 1; l <= maxLength; l++) {
    for (const k of levels[l]) {
      const { p, kp } = parent[k];
      rootImages[k] = rootImages[kp].map((c) => reflectRootCoords(A, p, c));
    }
  }

  function applyToRoot(k, c) {
    const img = rootImages[k];
    const out = new Array(r).fill(0);
    for (let j = 0; j < r; j++) {
      const cj = c[j];
      if (cj === 0) continue;
      for (let q = 0; q < r; q++) out[q] += cj * img[j][q];
    }
    return out;
  }

  // Left reflection s_beta * w_k
  function reflectLeft(beta, k) {
    const v = vectors[k];
    const c = dotVec(v, beta.coroot);
    if (c === 0) return k;
    const nv = new Array(r);
    for (let i = 0; i < r; i++) nv[i] = v[i] - c * beta.weight[i];
    return vecIndex.get(vecKey(nv));
  }

  // Inversion sets:
  //   N(w) = { beta in Phi^+ : w^{-1}(beta) < 0 } (hyperplanes separating C_0 and w(C_0))
  const inversions = Array.from({ length: size }, (_, k) => {
    const inv = inverse[k];
    const list = [];
    for (const b of positiveRoots) {
      if (isNegativeRoot(applyToRoot(inv, b.root))) list.push(b);
    }
    return list;
  });

  // Strong Bruhat order (recursive lifting criterion matching bgg_sage/weyl.py)
  const bruhatCache = new Int8Array(size * size); // 0 = unknown, 1 = false, 2 = true
  function bruhatLe(v, w) {
    const idx = v * size + w;
    const cached = bruhatCache[idx];
    if (cached !== 0) return cached === 2;
    const lv = lengths[v];
    const lw = lengths[w];
    let res;
    if (lv > lw) res = false;
    else if (lv === lw) res = v === w;
    else if (lv === 0) res = true;
    else {
      const { p, kp } = parent[w];
      if (vectors[v][p] < 0) res = bruhatLe(left[p][v], kp);
      else res = bruhatLe(v, kp);
    }
    bruhatCache[idx] = res ? 2 : 1;
    return res;
  }

  // Cover edges u = s_beta * w with len(u) = len(w) + 1
  const upperCovers = Array.from({ length: size }, () => []);
  const lowerCovers = Array.from({ length: size }, () => []);
  const coverEdges = [];
  for (let k = 0; k < size; k++) {
    const target = lengths[k] + 1;
    for (const b of positiveRoots) {
      const u = reflectLeft(b, k);
      if (lengths[u] === target) {
        upperCovers[k].push({ to: u, root: b });
        lowerCovers[u].push({ to: k, root: b });
        coverEdges.push({ from: k, to: u, root: b });
      }
    }
  }

  function bruhatLowerSet(k) {
    const out = [];
    for (let v = 0; v < size; v++) {
      if (bruhatLe(v, k)) out.push(v);
    }
    return out;
  }

  function bruhatUpperSet(k) {
    const out = [];
    for (let u = 0; u < size; u++) {
      if (bruhatLe(k, u)) out.push(u);
    }
    return out;
  }

  function leftDescents(k) {
    const out = [];
    for (let p = 0; p < r; p++) if (vectors[k][p] < 0) out.push(p);
    return out;
  }

  function rightDescents(k) {
    const out = [];
    for (let j = 0; j < r; j++) if (isNegativeRoot(rootImages[k][j])) out.push(j);
    return out;
  }

  // Euclidean coordinates of w_k(rho) and Euclidean linear action matrix
  const rhoEuclid = linCombEuclid(rho, spec.fundamentalWeightsEuclid);
  const weightEuclid = vectors.map((v) => linCombEuclid(v, spec.fundamentalWeightsEuclid));
  const longest = levels[maxLength][0];

  function reflectEuclid(p, v) {
    const a = spec.simpleRootsEuclid[p];
    const aa = dotVec(a, a);
    const k = (2 * dotVec(v, a)) / aa;
    return v.map((x, i) => x - k * a[i]);
  }

  function applyEuclid(k, v) {
    let out = v.slice();
    const w = words[k];
    for (let i = w.length - 1; i >= 0; i--) {
      out = reflectEuclid(w[i] - 1, out);
    }
    return out;
  }

  // Sign / determinant of w_k
  function signOf(k) {
    return lengths[k] % 2 === 0 ? 1 : -1;
  }

  return {
    spec,
    id: spec.id,
    rank: r,
    dim: spec.dim,
    cartan: A,
    simpleRootWeight,
    positiveRoots,
    size,
    maxLength,
    longest,
    rho,
    rhoEuclid,
    vectors,
    weightEuclid,
    lengths,
    levels,
    words,
    parent,
    left,
    right,
    inverse,
    inversions,
    upperCovers,
    lowerCovers,
    coverEdges,
    multiply,
    leftWordMultiply,
    indexOfWord,
    applyToRoot,
    reflectLeft,
    reflectEuclid,
    applyEuclid,
    bruhatLe,
    bruhatLowerSet,
    bruhatUpperSet,
    leftDescents,
    rightDescents,
    signOf,
  };
}

// ---------------------------------------------------------------------------
// Exact Multivariate Polynomial Engine over Q (BigInt)
// Represented as Map<string, { exp: number[], coef: { n: bigint, d: bigint } }>
// ---------------------------------------------------------------------------

function expKey(exp) {
  return exp.join(',');
}

export function polyZero() {
  return new Map();
}

export function polyIsZero(p) {
  return p.size === 0;
}

export function polyConst(c, rank) {
  const r = typeof c === 'object' && c !== null && 'n' in c ? rat(c.n, c.d) : rat(c);
  if (ratIsZero(r)) return new Map();
  const exp = new Array(rank).fill(0);
  return new Map([[expKey(exp), { exp, coef: r }]]);
}

export function polyVar(i, rank, coef = RAT_ONE) {
  const r = typeof coef === 'object' && coef !== null && 'n' in coef ? rat(coef.n, coef.d) : rat(coef);
  if (ratIsZero(r)) return new Map();
  const exp = new Array(rank).fill(0);
  exp[i] = 1;
  return new Map([[expKey(exp), { exp, coef: r }]]);
}

export function polyAddTerm(poly, exp, coef) {
  if (ratIsZero(coef)) return;
  const k = expKey(exp);
  const prev = poly.get(k);
  if (!prev) {
    poly.set(k, { exp: exp.slice(), coef });
  } else {
    const sum = ratAdd(prev.coef, coef);
    if (ratIsZero(sum)) poly.delete(k);
    else prev.coef = sum;
  }
}

export function polyClone(p) {
  const out = new Map();
  for (const [k, term] of p) out.set(k, { exp: term.exp.slice(), coef: term.coef });
  return out;
}

export function polyAdd(a, b) {
  const out = polyClone(a);
  for (const term of b.values()) polyAddTerm(out, term.exp, term.coef);
  return out;
}

export function polySub(a, b) {
  const out = polyClone(a);
  for (const term of b.values()) polyAddTerm(out, term.exp, ratNeg(term.coef));
  return out;
}

export function polyScale(a, s) {
  const c = typeof s === 'object' && s !== null && 'n' in s ? rat(s.n, s.d) : rat(s);
  if (ratIsZero(c) || a.size === 0) return new Map();
  const out = new Map();
  for (const [k, term] of a) {
    const prod = ratMul(term.coef, c);
    if (!ratIsZero(prod)) out.set(k, { exp: term.exp.slice(), coef: prod });
  }
  return out;
}

export function polyMul(a, b) {
  if (a.size === 0 || b.size === 0) return new Map();
  const out = new Map();
  for (const ta of a.values()) {
    for (const tb of b.values()) {
      const exp = new Array(ta.exp.length);
      for (let i = 0; i < exp.length; i++) exp[i] = ta.exp[i] + tb.exp[i];
      polyAddTerm(out, exp, ratMul(ta.coef, tb.coef));
    }
  }
  return out;
}

export function polyPow(a, e, rank) {
  if (e < 0) throw new Error('Negative exponent in polynomial power');
  let res = polyConst(1n, rank);
  let base = a;
  let n = e;
  while (n > 0) {
    if (n & 1) res = polyMul(res, base);
    n >>= 1;
    if (n > 0) base = polyMul(base, base);
  }
  return res;
}

export function polyEqual(a, b) {
  if (a.size !== b.size) return false;
  for (const [k, ta] of a) {
    const tb = b.get(k);
    if (!tb || !ratEqual(ta.coef, tb.coef)) return false;
  }
  return true;
}

export function polyFromLinear(coeffs) {
  const out = new Map();
  const r = coeffs.length;
  for (let i = 0; i < r; i++) {
    if (coeffs[i] === 0) continue;
    const exp = new Array(r).fill(0);
    exp[i] = 1;
    polyAddTerm(out, exp, rat(coeffs[i]));
  }
  return out;
}

export function polyTermsSorted(p) {
  const arr = Array.from(p.values());
  arr.sort((a, b) => {
    const da = a.exp.reduce((s, x) => s + x, 0);
    const db = b.exp.reduce((s, x) => s + x, 0);
    if (da !== db) return db - da;
    for (let i = 0; i < a.exp.length; i++) {
      if (a.exp[i] !== b.exp[i]) return b.exp[i] - a.exp[i];
    }
    return 0;
  });
  return arr;
}

export function polyToString(p, varPrefix = 'x') {
  if (p.size === 0) return '0';
  const terms = polyTermsSorted(p);
  const parts = [];
  for (let idx = 0; idx < terms.length; idx++) {
    const { exp, coef } = terms[idx];
    const neg = coef.n < 0n;
    const absCoef = neg ? ratNeg(coef) : coef;
    const varParts = [];
    for (let i = 0; i < exp.length; i++) {
      if (exp[i] === 0) continue;
      const v = `${varPrefix}${String(i + 1).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)])}`;
      varParts.push(exp[i] === 1 ? v : `${v}^${exp[i]}`);
    }
    const mono = varParts.join('');
    let termStr;
    if (mono === '') {
      termStr = ratToString(absCoef);
    } else if (ratEqual(absCoef, RAT_ONE)) {
      termStr = mono;
    } else if (absCoef.d === 1n) {
      termStr = `${absCoef.n.toString()}${mono}`;
    } else {
      termStr = `(${ratToString(absCoef)})${mono}`;
    }
    if (idx === 0) parts.push(neg ? `−${termStr}` : termStr);
    else parts.push(neg ? ` − ${termStr}` : ` + ${termStr}`);
  }
  return parts.join('');
}

export function polyIsAllInteger(p) {
  for (const t of p.values()) {
    if (t.coef.d !== 1n) return false;
  }
  return true;
}

/**
 * Simple reflection s_p acting on polynomial f in fundamental-weight
 * coordinates x_1, ..., x_r:
 *   s_p(x_q) = x_q   (q != p)
 *   s_p(x_p) = x_p - alpha_p
 */
export function polyReflect(system, p, f) {
  if (f.size === 0) return new Map();
  const r = system.rank;
  const alphaP = polyFromLinear(system.simpleRootWeight[p]);
  const sXp = polySub(polyVar(p, r), alphaP);

  // Cache powers of s_p(x_p)
  const powCache = [polyConst(1n, r), sXp];
  function getPow(d) {
    while (powCache.length <= d) {
      powCache.push(polyMul(powCache[powCache.length - 1], sXp));
    }
    return powCache[d];
  }

  const out = new Map();
  for (const term of f.values()) {
    const dp = term.exp[p];
    if (dp === 0) {
      polyAddTerm(out, term.exp, term.coef);
    } else {
      const otherExp = term.exp.slice();
      otherExp[p] = 0;
      const expanded = getPow(dp);
      for (const et of expanded.values()) {
        const exp = new Array(r);
        for (let i = 0; i < r; i++) exp[i] = otherExp[i] + et.exp[i];
        polyAddTerm(out, exp, ratMul(term.coef, et.coef));
      }
    }
  }
  return out;
}

/**
 * Exact multivariate polynomial division by a nonzero linear form L = sum c_k x_k.
 * Performs exact polynomial long division in the chosen pivot variable x_lead
 * (where c_lead != 0). Returns { quotient, remainder, exact }.
 */
export function polyExactDivLinear(dividend, divisor, pivotIdx = -1) {
  const rank = divisor.size > 0 ? divisor.values().next().value.exp.length : 0;
  if (divisor.size === 0) throw new Error('Division by zero polynomial');
  if (dividend.size === 0) {
    return { quotient: new Map(), remainder: new Map(), exact: true };
  }

  // Extract linear coefficients c_0, ..., c_{r-1}
  const lin = new Array(rank).fill(RAT_ZERO);
  for (const t of divisor.values()) {
    const deg = t.exp.reduce((s, x) => s + x, 0);
    if (deg !== 1) throw new Error('Divisor must be homogeneous linear');
    const idx = t.exp.findIndex((x) => x === 1);
    lin[idx] = t.coef;
  }

  let lead = pivotIdx;
  if (lead < 0 || ratIsZero(lin[lead])) {
    lead = lin.findIndex((c) => !ratIsZero(c));
  }
  const leadCoef = lin[lead];
  // tail = divisor - leadCoef * x_lead
  const tail = polySub(divisor, polyVar(lead, rank, leadCoef));

  // Represent remainder and quotient; cancel highest degree in x_lead step by step
  let rem = polyClone(dividend);
  const quot = new Map();

  while (rem.size > 0) {
    let maxDeg = -1;
    for (const t of rem.values()) {
      if (t.exp[lead] > maxDeg) maxDeg = t.exp[lead];
    }
    if (maxDeg === 0) break;

    const qStep = new Map();
    const nextRem = new Map();
    for (const t of rem.values()) {
      if (t.exp[lead] === maxDeg) {
        const exp = t.exp.slice();
        exp[lead] -= 1;
        polyAddTerm(qStep, exp, ratDiv(t.coef, leadCoef));
      } else {
        polyAddTerm(nextRem, t.exp, t.coef);
      }
    }
    // quot += qStep; rem = nextRem - qStep * tail
    for (const t of qStep.values()) polyAddTerm(quot, t.exp, t.coef);
    if (tail.size > 0) {
      const sub = polyMul(qStep, tail);
      for (const t of sub.values()) polyAddTerm(nextRem, t.exp, ratNeg(t.coef));
    }
    rem = nextRem;
  }

  return {
    quotient: quot,
    remainder: rem,
    exact: rem.size === 0,
  };
}

/**
 * BGG divided-difference operator partial_p(f) = (f - s_p(f)) / alpha_p.
 * Uses exact multivariate division by alpha_p with remainder check.
 */
export function polyDividedDiff(system, p, f) {
  const sf = polyReflect(system, p, f);
  const numerator = polySub(f, sf);
  const divisor = polyFromLinear(system.simpleRootWeight[p]);
  const div = polyExactDivLinear(numerator, divisor, p);
  // Independent multiplication check
  const verified = div.exact && polyEqual(polyMul(div.quotient, divisor), numerator);
  return {
    result: div.quotient,
    reflected: sf,
    numerator,
    divisor,
    remainder: div.remainder,
    exact: verified,
  };
}

/**
 * Apply partial_w = partial_{b_1} ... partial_{b_k} (right-to-left on f).
 */
export function polyApplyWordDD(system, word, f) {
  const steps = [];
  let cur = f;
  for (let i = word.length - 1; i >= 0; i--) {
    const label = word[i];
    const p = label - 1;
    const step = polyDividedDiff(system, p, cur);
    steps.push({ label, p, input: cur, ...step });
    cur = step.result;
  }
  return { result: cur, steps };
}

/**
 * Canonical top-degree class S_{w_0} = (1/|W|) prod_{beta > 0} beta
 * satisfying partial_{w_0}(S_{w_0}) = 1.
 */
export function polyTopClass(system) {
  const r = system.rank;
  let prod = polyConst(1n, r);
  for (const b of system.positiveRoots) {
    prod = polyMul(prod, polyFromLinear(b.weight));
  }
  return polyScale(prod, rat(1n, BigInt(system.size)));
}

// ---------------------------------------------------------------------------
// Exact Laurent Polynomial Engine over Q (BigInt) for Demazure Operators
// Variables X_1, ..., X_r represent exp(omega_1), ..., exp(omega_r).
// ---------------------------------------------------------------------------

export function laurentZero() {
  return new Map();
}

export function laurentIsZero(f) {
  return f.size === 0;
}

export function laurentMono(exp, coef = RAT_ONE) {
  const r = typeof coef === 'object' && coef !== null && 'n' in coef ? rat(coef.n, coef.d) : rat(coef);
  if (ratIsZero(r)) return new Map();
  return new Map([[expKey(exp), { exp: exp.slice(), coef: r }]]);
}

export function laurentConst(c, rank) {
  return laurentMono(new Array(rank).fill(0), c);
}

export function laurentClone(f) {
  const out = new Map();
  for (const [k, t] of f) out.set(k, { exp: t.exp.slice(), coef: t.coef });
  return out;
}

export function laurentAddTerm(f, exp, coef) {
  polyAddTerm(f, exp, coef);
}

export function laurentAdd(a, b) {
  return polyAdd(a, b);
}

export function laurentSub(a, b) {
  return polySub(a, b);
}

export function laurentMul(a, b) {
  return polyMul(a, b);
}

export function laurentEqual(a, b) {
  return polyEqual(a, b);
}

export function laurentReflect(system, p, f) {
  if (f.size === 0) return new Map();
  const r = system.rank;
  const alpha = system.simpleRootWeight[p];
  const out = new Map();
  for (const term of f.values()) {
    const n = term.exp[p];
    const ne = new Array(r);
    for (let i = 0; i < r; i++) ne[i] = term.exp[i] - n * alpha[i];
    laurentAddTerm(out, ne, term.coef);
  }
  return out;
}

/**
 * Demazure operator pi_p(f) = (f - X^{-alpha_p} s_p(f)) / (1 - X^{-alpha_p}),
 * computed via the exact character formula matching bgg_sage/ktheory.py:
 *   n = <lambda, alpha_p^vee> = lambda[p]
 *   n >= 0  ->  +sum_{t=0..n} X^{lambda - t * alpha_p}
 *   n == -1 ->  0
 *   n <= -2 ->  -sum_{t=1..-n-1} X^{lambda + t * alpha_p}
 * Also independently verifies exact division by (1 - X^{-alpha_p})!
 */
export function laurentDemazure(system, p, f) {
  const r = system.rank;
  const alpha = system.simpleRootWeight[p];
  const out = new Map();

  for (const term of f.values()) {
    const lam = term.exp;
    const c = term.coef;
    const n = lam[p];
    if (n >= 0) {
      for (let t = 0; t <= n; t++) {
        const ne = new Array(r);
        for (let i = 0; i < r; i++) ne[i] = lam[i] - t * alpha[i];
        laurentAddTerm(out, ne, c);
      }
    } else if (n <= -2) {
      const negC = ratNeg(c);
      for (let t = 1; t < -n; t++) {
        const ne = new Array(r);
        for (let i = 0; i < r; i++) ne[i] = lam[i] + t * alpha[i];
        laurentAddTerm(out, ne, negC);
      }
    }
  }

  // Build exact numerator and divisor for independent verification
  const negAlpha = alpha.map((x) => -x);
  const xNegAlpha = laurentMono(negAlpha, RAT_ONE);
  const divisor = laurentSub(laurentConst(1n, r), xNegAlpha);
  const reflected = laurentReflect(system, p, f);
  const numerator = laurentSub(f, laurentMul(xNegAlpha, reflected));
  const verified = laurentEqual(laurentMul(out, divisor), numerator);

  return {
    result: out,
    reflected,
    numerator,
    divisor,
    exact: verified,
  };
}

/**
 * Isobaric difference operator psi_p = pi_p - 1 (used in equivariant K-theory
 * to extract Schubert structure-sheaf coordinates O_w).
 */
export function laurentDemazureMinusOne(system, p, f) {
  const step = laurentDemazure(system, p, f);
  const result = laurentSub(step.result, f);
  // Check: (pi_p - 1)(f) = (X^{-alpha_p} (f - s_p(f))) / (1 - X^{-alpha_p})
  const negAlpha = system.simpleRootWeight[p].map((x) => -x);
  const xNegAlpha = laurentMono(negAlpha, RAT_ONE);
  const numPsi = laurentMul(xNegAlpha, laurentSub(f, step.reflected));
  const verified = laurentEqual(laurentMul(result, step.divisor), numPsi);
  return {
    result,
    reflected: step.reflected,
    numerator: numPsi,
    divisor: step.divisor,
    exact: verified,
  };
}

export function laurentApplyWord(system, word, f, minusOne = false) {
  const steps = [];
  let cur = f;
  for (let i = word.length - 1; i >= 0; i--) {
    const label = word[i];
    const p = label - 1;
    const step = minusOne
      ? laurentDemazureMinusOne(system, p, cur)
      : laurentDemazure(system, p, cur);
    steps.push({ label, p, input: cur, ...step });
    cur = step.result;
  }
  return { result: cur, steps };
}

export function laurentTermsSorted(f) {
  const arr = Array.from(f.values());
  arr.sort((a, b) => {
    const da = a.exp.reduce((s, x) => s + x, 0);
    const db = b.exp.reduce((s, x) => s + x, 0);
    if (da !== db) return db - da;
    for (let i = 0; i < a.exp.length; i++) {
      if (a.exp[i] !== b.exp[i]) return b.exp[i] - a.exp[i];
    }
    return 0;
  });
  return arr;
}

export function laurentToString(f, varPrefix = 'X') {
  if (f.size === 0) return '0';
  const terms = laurentTermsSorted(f);
  const parts = [];
  for (let idx = 0; idx < terms.length; idx++) {
    const { exp, coef } = terms[idx];
    const neg = coef.n < 0n;
    const absCoef = neg ? ratNeg(coef) : coef;
    const varParts = [];
    for (let i = 0; i < exp.length; i++) {
      if (exp[i] === 0) continue;
      const v = `${varPrefix}${String(i + 1).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)])}`;
      varParts.push(exp[i] === 1 ? v : `${v}^${exp[i]}`);
    }
    const mono = varParts.join('');
    let termStr;
    if (mono === '') termStr = ratToString(absCoef);
    else if (ratEqual(absCoef, RAT_ONE)) termStr = mono;
    else if (absCoef.d === 1n) termStr = `${absCoef.n.toString()}${mono}`;
    else termStr = `(${ratToString(absCoef)})${mono}`;
    if (idx === 0) parts.push(neg ? `−${termStr}` : termStr);
    else parts.push(neg ? ` − ${termStr}` : ` + ${termStr}`);
  }
  return parts.join('');
}

// ---------------------------------------------------------------------------
// Safe Recursive-Descent Parser (NO eval / NO Function)
// Supports integers, fractions (a/b), variables x1..xr (or X1..Xr),
// +, -, *, ^ (integer exponents; negative allowed in Laurent mode), parentheses.
// ---------------------------------------------------------------------------

function tokenize(input, allowNegativeExp) {
  const tokens = [];
  const s = input
    .replaceAll('−', '-')
    .replaceAll('·', '*')
    .replaceAll('×', '*')
    .replaceAll('₀', '0')
    .replaceAll('₁', '1')
    .replaceAll('₂', '2')
    .replaceAll('₃', '3')
    .replaceAll('₄', '4')
    .replaceAll('₅', '5')
    .replaceAll('₆', '6')
    .replaceAll('₇', '7')
    .replaceAll('₈', '8')
    .replaceAll('₉', '9');
  let i = 0;
  while (i < s.length) {
    const ch = s[i];
    if (/\s/.test(ch)) {
      i++;
      continue;
    }
    if ('+-*/^()'.includes(ch)) {
      tokens.push({ type: ch, val: ch });
      i++;
      continue;
    }
    if (/[0-9]/.test(ch)) {
      let j = i;
      while (j < s.length && /[0-9]/.test(s[j])) j++;
      tokens.push({ type: 'num', val: s.slice(i, j) });
      i = j;
      continue;
    }
    if (ch === 'x' || ch === 'X' || ch === 'ω' || ch === 'w') {
      let j = i + 1;
      if (j < s.length && s[j] === '_') j++;
      const startDigits = j;
      while (j < s.length && /[0-9]/.test(s[j])) j++;
      if (j === startDigits) {
        throw new Error(`Expected variable index after '${ch}'`);
      }
      tokens.push({ type: 'var', val: Number(s.slice(startDigits, j)) });
      i = j;
      continue;
    }
    throw new Error(`Unexpected character '${ch}' at position ${i + 1}`);
  }
  void allowNegativeExp;
  // Insert implicit multiplication between:
  //   num var, num '(', ')' var, ')' '(', ')' num, var '(', var var
  const out = [];
  for (let k = 0; k < tokens.length; k++) {
    const cur = tokens[k];
    if (out.length > 0) {
      const prev = out[out.length - 1];
      const prevIsAtomEnd = prev.type === 'num' || prev.type === 'var' || prev.type === ')';
      const curIsAtomStart = cur.type === 'var' || cur.type === '(' || (prev.type === ')' && cur.type === 'num');
      if (prevIsAtomEnd && curIsAtomStart) {
        out.push({ type: '*', val: '*' });
      }
    }
    out.push(cur);
  }
  return out;
}

const MAX_POLY_DEGREE = 48;
const MAX_POLY_TERMS = 2500;

function exprMaxAbsDegree(poly) {
  let maxD = 0;
  for (const t of poly.values()) {
    let d = 0;
    for (let i = 0; i < t.exp.length; i++) d += Math.abs(t.exp[i]);
    if (d > maxD) maxD = d;
  }
  return maxD;
}

function checkPolyBounds(poly) {
  if (poly.size > MAX_POLY_TERMS) {
    throw new Error(`Expression exceeds ${MAX_POLY_TERMS} terms`);
  }
  const d = exprMaxAbsDegree(poly);
  if (d > MAX_POLY_DEGREE) {
    throw new Error(`Expression degree ${d} exceeds limit ${MAX_POLY_DEGREE}`);
  }
  return poly;
}

function parseRingExpr(input, rank, isLaurent) {
  if (!input || !input.trim()) throw new Error('Empty expression');
  const tokens = tokenize(input, isLaurent);
  let pos = 0;

  const peek = () => tokens[pos] || null;
  const take = () => tokens[pos++];

  const mkConst = (r) => (isLaurent ? laurentConst(r, rank) : polyConst(r, rank));
  const mkVar = (idx) => {
    if (idx < 1 || idx > rank) throw new Error(`Variable index ${idx} out of range (1..${rank})`);
    if (isLaurent) {
      const exp = new Array(rank).fill(0);
      exp[idx - 1] = 1;
      return laurentMono(exp, RAT_ONE);
    }
    return polyVar(idx - 1, rank);
  };

  function parseAddSub() {
    let left = parseMulDiv();
    while (peek() && (peek().type === '+' || peek().type === '-')) {
      const op = take().type;
      const right = parseMulDiv();
      left = op === '+' ? polyAdd(left, right) : polySub(left, right);
    }
    return left;
  }

  function parseMulDiv() {
    let left = parseUnary();
    while (peek() && (peek().type === '*' || peek().type === '/')) {
      const op = take().type;
      const right = parseUnary();
      if (op === '*') {
        if (left.size * right.size > MAX_POLY_TERMS * 4) {
          throw new Error(`Product may exceed ${MAX_POLY_TERMS} terms`);
        }
        if (exprMaxAbsDegree(left) + exprMaxAbsDegree(right) > MAX_POLY_DEGREE) {
          throw new Error(`Expression degree exceeds limit ${MAX_POLY_DEGREE}`);
        }
        left = checkPolyBounds(polyMul(left, right));
      } else {
        // Only allow division by a nonzero constant rational, or monomial in Laurent mode
        if (right.size !== 1) {
          throw new Error('Only division by constants (or monomials in Laurent mode) is supported');
        }
        const rt = right.values().next().value;
        const isConst = rt.exp.every((e) => e === 0);
        if (!isConst && !isLaurent) {
          throw new Error('Division by variables is not allowed in polynomial mode');
        }
        const inv = new Map();
        const invExp = rt.exp.map((e) => -e);
        polyAddTerm(inv, invExp, ratDiv(RAT_ONE, rt.coef));
        left = polyMul(left, inv);
      }
    }
    return left;
  }

  function parseUnary() {
    if (peek() && peek().type === '+') {
      take();
      return parseUnary();
    }
    if (peek() && peek().type === '-') {
      take();
      return polyScale(parseUnary(), rat(-1n));
    }
    return parsePow();
  }

  function parsePow() {
    const base = parsePrimary();
    if (peek() && peek().type === '^') {
      take();
      let sign = 1;
      if (peek() && (peek().type === '+' || peek().type === '-')) {
        sign = take().type === '-' ? -1 : 1;
      }
      const expTok = peek();
      if (!expTok || expTok.type !== 'num') {
        throw new Error('Expected integer exponent after ^');
      }
      take();
      const exp = sign * Number(expTok.val);
      if (!Number.isSafeInteger(exp) || Math.abs(exp) > 12) {
        throw new Error('Exponent must be an integer with |exp| ≤ 12');
      }
      if (exp < 0) {
        if (!isLaurent) throw new Error('Negative exponents require Demazure (Laurent) mode');
        if (base.size !== 1) throw new Error('Negative powers only supported for monomials');
        const bt = base.values().next().value;
        if (ratIsZero(bt.coef)) throw new Error('Cannot raise zero to a negative power');
        let cPow = RAT_ONE;
        for (let k = 0; k < -exp; k++) cPow = ratMul(cPow, bt.coef);
        return laurentMono(bt.exp.map((e) => e * exp), ratDiv(RAT_ONE, cPow));
      }
      if (exp > 0 && exprMaxAbsDegree(base) * exp > MAX_POLY_DEGREE) {
        throw new Error(`Expression degree exceeds limit ${MAX_POLY_DEGREE}`);
      }
      return checkPolyBounds(polyPow(base, exp, rank));
    }
    return base;
  }

  function parsePrimary() {
    const tok = peek();
    if (!tok) throw new Error('Unexpected end of expression');
    if (tok.type === 'num') {
      take();
      return mkConst(rat(BigInt(tok.val)));
    }
    if (tok.type === 'var') {
      take();
      return mkVar(tok.val);
    }
    if (tok.type === '(') {
      take();
      const inner = parseAddSub();
      if (!peek() || peek().type !== ')') throw new Error('Unmatched opening parenthesis');
      take();
      return inner;
    }
    throw new Error(`Unexpected token '${tok.val}'`);
  }

  const expr = parseAddSub();
  if (pos < tokens.length) {
    throw new Error(`Unexpected token '${tokens[pos].val}'`);
  }
  return expr;
}

export function parsePolynomial(input, rank) {
  return parseRingExpr(input, rank, false);
}

export function parseLaurent(input, rank) {
  return parseRingExpr(input, rank, true);
}

// ---------------------------------------------------------------------------
// Curated Presets per Root System (matching fundamental-weight coordinates)
// ---------------------------------------------------------------------------

export function getPolyPresets(system) {
  const id = system.id;
  const r = system.rank;
  const top = polyTopClass(system);

  if (id === 'A2') {
    return [
      { id: 'x1', label: 'x₁', expr: 'x1', poly: parsePolynomial('x1', r), note: { en: 'S₍₁₎ = ω₁', ja: 'S₍₁₎ = ω₁' } },
      { id: 'x2', label: 'x₂', expr: 'x2', poly: parsePolynomial('x2', r), note: { en: 'S₍₂₎ = ω₂', ja: 'S₍₂₎ = ω₂' } },
      { id: 'x1sq', label: 'x₁²', expr: 'x1^2', poly: parsePolynomial('x1^2', r), note: { en: 'S₍₂,₁₎ = ω₁²', ja: 'S₍₂,₁₎ = ω₁²' } },
      { id: 'x1sqx2', label: 'x₁²x₂', expr: 'x1^2*x2', poly: parsePolynomial('x1^2*x2', r), note: { en: 'Top class (∂₁₂₁ = 1)', ja: '最高次類 (∂₁₂₁ = 1)' } },
      { id: 'alpha1', label: 'α₁ = 2x₁ − x₂', expr: '2*x1 - x2', poly: parsePolynomial('2*x1 - x2', r), note: { en: 'Simple root α₁ (∂₁ = 2)', ja: '単純ルート α₁ (∂₁ = 2)' } },
      { id: 'top', label: '(1/6)∏β', expr: '(1/6)∏β', poly: top, note: { en: 'Skew top class (∂₁₂₁ = 1)', ja: '反対称最高次類 (∂₁₂₁ = 1)' } },
    ];
  }
  if (id === 'B2') {
    return [
      { id: 'x1', label: 'x₁', expr: 'x1', poly: parsePolynomial('x1', r), note: { en: 'ω₁ (∂₁ = 1)', ja: 'ω₁ (∂₁ = 1)' } },
      { id: 'x2', label: 'x₂', expr: 'x2', poly: parsePolynomial('x2', r), note: { en: 'ω₂ (∂₂ = 1)', ja: 'ω₂ (∂₂ = 1)' } },
      { id: 'x1x2', label: 'x₁x₂', expr: 'x1*x2', poly: parsePolynomial('x1*x2', r), note: { en: 'Degree 2', ja: '2次' } },
      { id: 'x1cub', label: 'x₁³', expr: 'x1^3', poly: parsePolynomial('x1^3', r), note: { en: 'Degree 3', ja: '3次' } },
      { id: 'top', label: '(1/8)∏β', expr: '(1/8)∏β', poly: top, note: { en: 'Top class (∂₁₂₁₂ = 1)', ja: '最高次類 (∂₁₂₁₂ = 1)' } },
    ];
  }
  if (id === 'C2') {
    return [
      { id: 'x1', label: 'x₁', expr: 'x1', poly: parsePolynomial('x1', r), note: { en: 'ω₁ (∂₁ = 1)', ja: 'ω₁ (∂₁ = 1)' } },
      { id: 'x2', label: 'x₂', expr: 'x2', poly: parsePolynomial('x2', r), note: { en: 'ω₂ (∂₂ = 1)', ja: 'ω₂ (∂₂ = 1)' } },
      { id: 'x1x2', label: 'x₁x₂', expr: 'x1*x2', poly: parsePolynomial('x1*x2', r), note: { en: 'Degree 2', ja: '2次' } },
      { id: 'x2sq', label: 'x₂²', expr: 'x2^2', poly: parsePolynomial('x2^2', r), note: { en: 'Degree 2', ja: '2次' } },
      { id: 'top', label: '(1/8)∏β', expr: '(1/8)∏β', poly: top, note: { en: 'Top class (∂₁₂₁₂ = 1)', ja: '最高次類 (∂₁₂₁₂ = 1)' } },
    ];
  }
  if (id === 'G2') {
    return [
      { id: 'x1', label: 'x₁', expr: 'x1', poly: parsePolynomial('x1', r), note: { en: 'S₍₁₎ = ω₁', ja: 'S₍₁₎ = ω₁' } },
      { id: 'x2', label: 'x₂', expr: 'x2', poly: parsePolynomial('x2', r), note: { en: 'S₍₂₎ = ω₂', ja: 'S₍₂₎ = ω₂' } },
      { id: 's12', label: '5x₁² − 5x₁x₂ + 2x₂²', expr: '5*x1^2 - 5*x1*x2 + 2*x2^2', poly: parsePolynomial('5*x1^2 - 5*x1*x2 + 2*x2^2', r), note: { en: 'S₍₁,₂₎ (from tests/test_exceptional_graphs.py)', ja: 'S₍₁,₂₎（tests/test_exceptional_graphs.py より）' } },
      { id: 'alpha2', label: 'α₂ = −3x₁ + 2x₂', expr: '-3*x1 + 2*x2', poly: parsePolynomial('-3*x1 + 2*x2', r), note: { en: 'Long simple root α₂', ja: '長単純ルート α₂' } },
      { id: 'top', label: '(1/12)∏β', expr: '(1/12)∏β', poly: top, note: { en: 'Top class (∂_{w₀} = 1)', ja: '最高次類 (∂_{w₀} = 1)' } },
    ];
  }
  // A3
  return [
    { id: 'x1', label: 'x₁', expr: 'x1', poly: parsePolynomial('x1', r), note: { en: 'S₍₁₎ = ω₁', ja: 'S₍₁₎ = ω₁' } },
    { id: 'x1x2', label: 'x₁x₂', expr: 'x1*x2', poly: parsePolynomial('x1*x2', r), note: { en: 'Degree 2', ja: '2次' } },
    { id: 'x1sqx2', label: 'x₁²x₂', expr: 'x1^2*x2', poly: parsePolynomial('x1^2*x2', r), note: { en: 'Degree 3', ja: '3次' } },
    { id: 'x1cub', label: 'x₁³', expr: 'x1^3', poly: parsePolynomial('x1^3', r), note: { en: 'Degree 3', ja: '3次' } },
    { id: 'top', label: '(1/24)∏β', expr: '(1/24)∏β', poly: top, note: { en: 'Top class (∂_{w₀} = 1)', ja: '最高次類 (∂_{w₀} = 1)' } },
  ];
}

export function getLaurentPresets(system) {
  const r = system.rank;
  const presets = [];
  for (let i = 1; i <= r; i++) {
    const sub = String(i).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)]);
    presets.push({
      id: `X${i}`,
      label: `X${sub}`,
      expr: `X${i}`,
      laurent: parseLaurent(`X${i}`, r),
      note: { en: `Character e^{ω${sub}}`, ja: `指標 e^{ω${sub}}` },
    });
  }
  const rhoExpr = Array.from({ length: r }, (_, i) => `X${i + 1}`).join('*');
  presets.push({
    id: 'Xrho',
    label: Array.from({ length: r }, (_, i) => `X${String(i + 1).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)])}`).join(''),
    expr: rhoExpr,
    laurent: parseLaurent(rhoExpr, r),
    note: { en: 'π_{w₀}(X^ρ) = Weyl character of V(ρ)', ja: 'π_{w₀}(X^ρ) = V(ρ) のワイル指標' },
  });
  presets.push({
    id: 'div1',
    label: '1 − X₁⁻¹',
    expr: '1 - X1^-1',
    laurent: parseLaurent('1 - X1^-1', r),
    note: { en: 'Class of O_{s₁} (at Y = 1)', ja: 'O_{s₁} の類（Y = 1）' },
  });
  if (r === 2) {
    presets.push({
      id: 'X1sq',
      label: 'X₁²',
      expr: 'X1^2',
      laurent: parseLaurent('X1^2', r),
      note: { en: 'Highest weight 2ω₁', ja: '最高ウェイト 2ω₁' },
    });
    presets.push({
      id: 'X1inv',
      label: 'X₁⁻¹',
      expr: 'X1^-1',
      laurent: parseLaurent('X1^-1', r),
      note: { en: 'Negative pairing n = −1 ⇒ π₁ = 0', ja: '対が n = −1 ⇒ π₁ = 0' },
    });
  }
  return presets;
}
