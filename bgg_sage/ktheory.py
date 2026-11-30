r"""
`T`-equivariant `K`-theory of `G/P` (with rational coefficients) in three presentations.

* **Borel**: Laurent polynomials in ``X_k = e^{x_k}`` (line bundles on `G/P`) and
  ``Y_k = e^{y_k}`` (characters of `T`), `K_T(G/P)\otimes\QQ =
  R(T)^{W_P}\otimes_{R(T)^W}R(T)`.
* **Schubert**: the basis `O_w=[\mathcal O_{X^w}]` of structure sheaves of (opposite)
  Schubert varieties, `w\in W^P`, coefficients in `R(T)=\QQ[Y^{\pm1}]`.
* **GKM**: restrictions to the fixed points.

Conventions (compatible with the cohomology module):

* Demazure operator `\pi_i f=(f-X^{-\alpha_i}s_if)/(1-X^{-\alpha_i})` on ``X``;
  `\pi_iO_w=O_{ws_i}` if `ws_i<w`, else `O_w`;
* localisation `X^\lambda|_v=Y^{v\lambda}`; `O_w|_w=\prod_{\beta>0,\,w^{-1}\beta<0}(1-Y^\beta)`;
* `\chi(O_w)=1`.

Lattice. The exponent lattice includes the fundamental weights and pairs
integrally with the coroots. The default uses ambient coordinates for
types A (`GL_n`) and C (`Sp_{2n}`) when the flag uses them, and
fundamental-weight coordinates otherwise.

Double Grothendieck polynomials are obtained from a point representative
`\mathfrak G_{w_0}` by `\pi_{w^{-1}w_0}`. The default representatives of
the unit and simple Schubert divisors use the structure sheaf sequences
directly: `1` and `1-Y^{\omega_i}/X^{\omega_i}`, respectively.

* type `A_n`: `\mathfrak G_{w_0}=\prod_{i+j\le n+1}(1-Y_j/X_i)` (with ``x_i=1-X_i^{-1}``,
  ``y_j=1-Y_j`` this is Lascoux--Schuetzenberger's `\prod(x_i+y_j-x_iy_j)`);
* type `C_n`: `\prod_{i\le j}(1-Y_j/X_i)\prod_{i<j}(1-1/(X_iY_j))`;
* other types: `\mathfrak G_{w_0}` is computed in the Steinberg basis
  `\{X^{\lambda_u}\}` of `R(T)` over `R(T)^W`.
"""

from sage.all import QQ, ZZ, SageObject, LaurentPolynomialRing, identity_matrix, matrix, prod
from sage.structure.element import Element as _SageElement

from .cohomology import SchubertBasis, GKMSpace


class EquivariantKTheory(SageObject):
    r"""`K_T(G/P)\otimes\QQ` with its Borel, Schubert and GKM presentations.

    EXAMPLES::

        sage: from bgg_sage import FlagManifold
        sage: K = FlagManifold('A2').k_theory()
        sage: O = K.schubert_class
        sage: O(1) * O(2) == O((1,2)) + O((2,1)) - O((1,2,1))
        True
    """

    def __hash__(self):
        return id(self)

    def __eq__(self, other):
        return self is other

    def __ne__(self, other):
        return self is not other

    #: largest |W| for which the Steinberg-basis top class is attempted
    STEINBERG_LIMIT = 1000

    @staticmethod
    def default_coordinates(flag):
        """``'e'`` for types A and C (if the flag uses them), ``'w'`` otherwise."""
        typ, n = flag._type()
        if typ in ('A', 'C') and flag.coordinates == 'e':
            return 'e'
        return 'w'

    def __init__(self, flag, coordinates=None):
        self.flag = flag
        self.W = flag.weyl
        rd = self.root_data = flag.root_data
        if coordinates is None:
            coordinates = self.default_coordinates(flag)
        self.coordinates = coordinates
        coords = rd.coordinates(coordinates)
        self.coords = coords
        m = coords.dimension
        self.m = m
        r = rd.rank
        for p in range(r):
            weight = coords.from_weight([int(q == p) for q in range(r)])
            if any(c not in ZZ for c in weight):
                raise ValueError("K-theory requires an exponent lattice containing all fundamental weights")
        mats = []
        for p in range(r):
            S = coords.reflection[p]
            if any(x not in ZZ for x in S.list()):
                raise ValueError("the %s-lattice is not W-stable; use coordinates='w' for K-theory"
                                 % coords.name)
            mats.append(matrix(ZZ, S))
        self._refl = mats
        if any(x not in ZZ for row in coords.pairing.rows() for x in row):
            raise ValueError("non-integral pairing; use coordinates='w' for K-theory")
        self._pair = [[int(x) for x in coords.pairing.row(p)] for p in range(r)]
        self._alpha = [tuple(int(x) for x in coords.from_root([1 if q == p else 0 for q in range(r)]))
                       for p in range(r)]
        yn = ['Y%d' % (k + 1) for k in range(m)]
        xn = ['X%d' % (k + 1) for k in range(m)]
        self.base_ring = LaurentPolynomialRing(QQ, m, yn)
        self.borel_ring = LaurentPolynomialRing(QQ, 2 * m, xn + yn)
        self.schubert_basis = SchubertBasis(self, self.base_ring, 'O')
        self.gkm_space = GKMSpace(self, self.base_ring)
        self._zero = self.base_ring.zero()
        self._one = self.base_ring.one()
        self._psi = {}
        self._rdesc = {}
        self._prod_cache = {}
        self._mat_cache = {}
        self._mono_cache = {}
        self._grothendieck = {}
        self._custom_top = None
        self._computed_top = None

    def _repr_(self):
        return "Equivariant K-theory of %s" % (self.flag,)

    # ------------------------------------------------------------------
    def _idx(self, w):
        return self.W.element(w)

    def schubert_class(self, w):
        """`O_w`, the class of the structure sheaf of the Schubert variety `X^w`."""
        return self.schubert_basis.monomial(self.W.words[self._idx(w)])

    O = schubert_class

    def gens(self):
        return self.borel_ring.gens()

    def _schubert_from_dict(self, d):
        W = self.W
        return self.schubert_basis._from_dict({W.words[k]: c for k, c in d.items()}, remove_zeros=True)

    def _schubert_to_dict(self, c):
        W = self.W
        return {W.index(w): a for w, a in c.monomial_coefficients().items()}

    def _gkm_from_dict(self, f):
        W = self.W
        return self.gkm_space._from_dict({W.words[k]: c for k, c in f.items()}, remove_zeros=True)

    def _gkm_to_dict(self, g):
        W = self.W
        return {W.index(w): a for w, a in g.monomial_coefficients().items()}

    def _kind(self, x):
        if isinstance(x, _SageElement):
            P = x.parent()
            if P is self.schubert_basis:
                return 'schubert'
            if P is self.gkm_space:
                return 'gkm'
        return 'borel'

    # ------------------------------------------------------------------
    #  exponent level helpers
    # ------------------------------------------------------------------
    def _Ymono(self, vec):
        """``Y^vec`` (cached)."""
        vec = tuple(int(c) for c in vec)
        v = self._mono_cache.get(vec)
        if v is None:
            v = self.base_ring({vec: 1})
            self._mono_cache[vec] = v
        return v

    def _root_vec(self, c):
        return tuple(int(x) for x in self.coords.from_root(c))

    def _elt_matrix(self, k):
        M = self._mat_cache.get(k)
        if M is None:
            if k == 0:
                M = identity_matrix(ZZ, self.m)
            else:
                p, kp = self.W.parent[k]
                M = self._refl[p] * self._elt_matrix(kp)
            M.set_immutable()
            self._mat_cache[k] = M
        return M

    def demazure(self, i, f):
        r"""Demazure operator `\pi_i` on the ``X`` variables of a Borel Laurent polynomial."""
        p = self.root_data.position[i]
        return self.borel_ring(self._demazure_dict(p, self.borel_ring(f).dict()))

    def _demazure_dict(self, p, d):
        m = self.m
        a = self._alpha[p]
        pr = self._pair[p]
        out = {}
        for e, c in d.items():
            e = tuple(e)
            lam = e[:m]
            n = sum(x * y for x, y in zip(pr, lam))
            if n >= 0:
                for t in range(n + 1):
                    ne = tuple(lam[k] - t * a[k] for k in range(m)) + e[m:]
                    out[ne] = out.get(ne, 0) + c
            elif n <= -2:
                for t in range(1, -n):
                    ne = tuple(lam[k] + t * a[k] for k in range(m)) + e[m:]
                    out[ne] = out.get(ne, 0) - c
        return {e: c for e, c in out.items() if c}

    def demazure_word(self, w, f):
        r"""`\pi_{b_1}\cdots\pi_{b_k}f` for ``w = (b_1,...,b_k)``."""
        d = self.borel_ring(f).dict()
        for p in reversed(self.root_data.word_positions(w)):
            d = self._demazure_dict(p, d)
        return self.borel_ring(d)

    def reflect_x(self, i, f):
        """`s_i` acting on the ``X`` variables."""
        p = self.root_data.position[i]
        S = self._refl[p]
        m = self.m
        out = {}
        for e, c in self.borel_ring(f).dict().items():
            e = tuple(e)
            ne = tuple(S * vector_ZZ(e[:m])) + e[m:]
            out[ne] = out.get(ne, 0) + c
        return self.borel_ring(out)

    # ------------------------------------------------------------------
    #  K-theoretic localisations of Schubert classes
    # ------------------------------------------------------------------
    def _right_descent_set(self, k):
        s = self._rdesc.get(k)
        if s is None:
            s = frozenset(self.W.right_descents(k))
            self._rdesc[k] = s
        return s

    def psi(self, w, v):
        r"""`O_w|_v`."""
        return self._psi_entry(self._idx(w), self._idx(v))

    localization = psi

    def _psi_entry(self, w, v):
        key = (w, v)
        val = self._psi.get(key)
        if val is not None:
            return val
        W = self.W
        lw, lv = W.lengths[w], W.lengths[v]
        if lw == 0:
            return self._one
        if lw > lv or (lw == lv and w != v):
            val = self._zero
        elif not W.bruhat_le(w, v):
            val = self._zero
        elif W.parabolic:
            # left recursion (stays inside W^P): v = s_p v1
            #   O_w|_v = s_p(O_w|_v1)                                       if s_p w > w
            #          = Y^a s_p(O_w|_v1) + (1 - Y^a) s_p(O_{s_p w}|_v1)     if s_p w < w
            p, v1 = W.parent[v]
            val = self._reflect_Y(p, self._psi_entry(w, v1))
            if W.vectors[w][p] < 0:
                Ya = self._Ymono(self._alpha[p])
                val = Ya * val + (1 - Ya) * self._reflect_Y(p, self._psi_entry(W.left[p][w], v1))
        else:
            word = W.words[v]
            j = self.root_data.position[word[-1]]
            v1 = W._word_index[word[:-1]]
            val = self._psi_entry(w, v1)
            if j in self._right_descent_set(w):
                Yg = self._Ymono(self._root_vec(W.root_image(v1, j)))
                val = Yg * val - (Yg - 1) * self._psi_entry(W.right_multiply(w, j), v1)
        self._psi[key] = val
        return val

    def _reflect_Y(self, p, a):
        """`s_p` acting on an element of the representation ring."""
        if not a or a.is_constant():
            return a
        S = self._refl[p]
        out = {}
        for e, c in a.dict().items():
            ne = tuple(int(t) for t in S * vector_ZZ(tuple(e)))
            out[ne] = out.get(ne, 0) + c
        return self.base_ring(out)

    def gkm_class(self, w):
        return self.to_gkm(self.schubert_class(w))

    # ------------------------------------------------------------------
    #  conversions
    # ------------------------------------------------------------------
    def to_schubert(self, x):
        k = self._kind(x)
        if k == 'schubert':
            return x
        if k == 'borel':
            return self.borel_to_schubert(x)
        return self.gkm_to_schubert(x)

    def to_gkm(self, x):
        k = self._kind(x)
        if k == 'gkm':
            return x
        if k == 'schubert':
            return self.schubert_to_gkm(x)
        return self.borel_to_gkm(x)

    def to_borel(self, x):
        k = self._kind(x)
        if k == 'borel':
            return self._parabolic_polynomial(x)
        if k == 'gkm':
            x = self.gkm_to_schubert(x)
        return self.schubert_to_borel(x)

    def schubert_to_gkm(self, c):
        W = self.W
        f = {}
        for w, a in self._schubert_to_dict(c).items():
            for v in W.bruhat_upper_set(w):
                x = self._psi_entry(w, v)
                if x:
                    f[v] = f.get(v, 0) + a * x
        return self._gkm_from_dict(f)

    def gkm_to_schubert(self, g):
        return self._schubert_from_dict(self._gkm_dict_to_schubert(self._gkm_to_dict(g)))

    def _gkm_dict_to_schubert(self, r):
        W = self.W
        r = {k: v for k, v in r.items() if v}
        res = {}
        # Indices increase with length. Each subtraction only affects strict
        # successors, so a single traversal suffices even for dense classes.
        for v in range(min(r, default=W.size), W.size):
            value = r.pop(v, None)
            if value is None:
                continue
            d = self._psi_entry(v, v)
            q = value // d
            if q * d != value:
                raise ValueError("not a GKM class at %s" % (W.words[v],))
            res[v] = q
            for u in W.bruhat_upper_set(v):
                if u == v:
                    continue
                x = self._psi_entry(v, u)
                if not x:
                    continue
                val = r.get(u, 0) - q * x
                if val:
                    r[u] = val
                else:
                    r.pop(u, None)
            if not r:
                break
        return res

    def localize(self, f, v):
        """Restriction of a Borel Laurent polynomial to the fixed point ``v``."""
        return self._localize_dict(self._parabolic_polynomial(f).dict(), self._idx(v))

    def _localize_dict(self, d, k):
        m = self.m
        M = self._elt_matrix(k)
        out = {}
        for e, c in d.items():
            e = tuple(e)
            lam = e[:m]
            vl = M * vector_ZZ(lam) if any(lam) else (0,) * m
            ne = tuple(int(a) + b for a, b in zip(vl, e[m:]))
            out[ne] = out.get(ne, 0) + c
        return self.base_ring({e: c for e, c in out.items() if c})

    def borel_to_gkm(self, f):
        d = self._parabolic_polynomial(f).dict()
        out = {}
        for k in range(self.W.size):
            val = self._localize_dict(d, k)
            if val:
                out[k] = val
        return self._gkm_from_dict(out)

    def borel_to_schubert(self, f):
        r"""Borel -> Schubert: `f=\sum_w\big((\pi_{b_1}-1)\cdots(\pi_{b_k}-1)f\big)|_{X=Y}\,O_w`
        for `w=s_{b_1}\cdots s_{b_k}` (one Demazure step per element of `W^P`)."""
        return self._schubert_from_dict(self._borel_dict_to_schubert(self._parabolic_polynomial(f).dict()))

    def _at_identity(self, d):
        m = self.m
        out = {}
        for e, c in d.items():
            ne = tuple(e[k] + e[m + k] for k in range(m))
            out[ne] = out.get(ne, 0) + c
        return self.base_ring({e: c for e, c in out.items() if c})

    def _borel_dict_to_schubert(self, d):
        W = self.W
        d = {tuple(e): c for e, c in d.items() if c}
        res = {}
        c0 = self._at_identity(d)
        if c0:
            res[0] = c0
        prev = {0: d}
        for l in range(1, W.max_length + 1):
            cur = {}
            for k in W.level(l):
                p, kp = W.parent[k]
                g = prev.get(kp)
                if not g:
                    continue
                h = self._demazure_minus_one(p, g)
                if h:
                    cur[k] = h
                    c = self._at_identity(h)
                    if c:
                        res[k] = c
            if not cur:
                break
            prev = cur
        return res

    def _demazure_minus_one(self, p, d):
        h = self._demazure_dict(p, d)
        for e, c in d.items():
            h[e] = h.get(e, 0) - c
        return {e: c for e, c in h.items() if c}

    def _full_coefficients(self, f):
        """Yield nonzero G/B Schubert coefficients and their chambers w(rho).

        Walk the canonical left-descent tree. A zero Demazure difference
        prunes the entire subtree, and the full Weyl group is never stored.
        """
        rd = self.root_data
        def visit(weight, terms):
            c = self._at_identity(terms)
            if c:
                yield weight, c
            for p, a in enumerate(weight):
                if a > 0:
                    child = rd.reflect_weight(p, weight)
                    if all(t > 0 for t in child[:p]):
                        h = self._demazure_minus_one(p, terms)
                        if h:
                            yield from visit(child, h)

        return visit((1,) * rd.rank, {tuple(e): c for e, c in f.dict().items()})

    def _parabolic_polynomial(self, f):
        """Return a Levi-invariant representative, checking descent in K_T(G/B)."""
        f = self.borel_ring(f)
        if not self.W.parabolic:
            return f
        # Representatives may differ by Borel relations. The longest Levi
        # Demazure operator projects onto invariants and fixes descending classes.
        if all(self.reflect_x(i, f) == f for i in self.W.parabolic):
            return f
        rd = self.root_data
        positions = [rd.position[i] for i in self.W.parabolic]
        weight = (1,) * rd.rank
        terms = f.dict()
        while (p := next((p for p in positions if weight[p] > 0), None)) is not None:
            terms = self._demazure_dict(p, terms)
            weight = rd.reflect_weight(p, weight)
        invariant = self.borel_ring(terms)
        if next(self._full_coefficients(f - invariant), None) is not None:
            raise ValueError("Borel class does not descend to G/P")
        return invariant

    # Schubert -> Borel via double Grothendieck polynomials -------------
    def _ambient_monomial_vector(self, v):
        """Exponent vector (K-theory coordinates) of an ambient vector, or ``None`` if it is
        not in the lattice."""
        from sage.all import vector as _vec
        rd = self.root_data
        v = _vec(QQ, v)
        if self.coords.name == 'e':
            e = v
        else:
            lam = [v.dot_product(c) for c in rd.simple_coroots_ambient]
            e = self.coords.from_weight(lam)
        if any(x not in ZZ for x in e):
            return None
        return tuple(int(x) for x in e)

    def _closed_top(self):
        r"""Product formula for `\mathfrak G_{w_0}` (types A and C), else ``None``."""
        typ, n = self.flag._type()
        if typ not in ('A', 'C'):
            return None
        rd = self.root_data
        d = rd.ambient_dimension
        m = self.m
        eps = [self._ambient_monomial_vector([1 if j == k else 0 for j in range(d)]) for k in range(d)]
        if any(e is None for e in eps):
            return None
        L = self.borel_ring

        def mono(x_exp, y_exp):
            return L({tuple(x_exp) + tuple(y_exp): 1})

        def neg(e):
            return tuple(-a for a in e)
        z = (0,) * m
        if typ == 'A':
            return prod((1 - mono(neg(eps[i]), eps[j]) for i in range(n) for j in range(n - i)), L.one())
        T = prod((1 - mono(neg(eps[i]), eps[j]) for i in range(n) for j in range(i, n)), L.one())
        return T * prod((1 - mono(neg(eps[i]), neg(eps[j])) for i in range(n) for j in range(i + 1, n)),
                        L.one())

    def steinberg_weights(self):
        r"""Steinberg's weights `\lambda_u=u^{-1}\big(\sum_{i:\,s_iu<u}\omega_i\big)` (weight
        coordinates); `\{X^{\lambda_u}\}_{u\in W}` is a basis of `R(T)` over `R(T)^W`
        (`G` simply connected)."""
        F = self.flag.full_flag()
        W = F.weyl
        r = self.root_data.rank
        out = []
        for u in range(W.size):
            D = W.left_descents(u)
            mu = tuple(1 if p in D else 0 for p in range(r))
            out.append(W.weight_action(W.inverse(u), mu))
        return out

    def _steinberg_top(self):
        r"""`\mathfrak G_{w_0}` in the Steinberg basis: the unique
        `\sum_u a_u(Y)X^{\lambda_u}` whose Schubert expansion is `O_{w_0}`.

        The Schubert expansions of the `X^{\lambda_u}` form a matrix over `R(T)` which is
        invertible; it is inverted by Gaussian elimination with monomial (unit) pivots,
        so no fractions occur."""
        W = self.W
        if W.parabolic:
            raise ValueError("internal: call on G/B")
        n = W.size
        m = self.m
        T = self.base_ring
        lam = self.steinberg_weights()
        lam_e = [tuple(int(x) for x in self.coords.from_weight(l)) for l in lam]
        z = (0,) * m
        rows = {w: {} for w in range(n)}
        for u in range(n):
            for w, a in self._borel_dict_to_schubert({lam_e[u] + z: QQ(1)}).items():
                rows[w][u] = a
        target = W.longest
        aug = {w: (T.one() if w == target else T.zero()) for w in range(n)}

        def unit(a):
            return a != 0 and len(a.dict()) == 1

        # Gauss-Jordan elimination with monomial pivots; rows are chosen shortest first
        # (lazy heap), a column index avoids scanning untouched rows.
        import heapq
        colrows = {u: set() for u in range(n)}
        for w, rw in rows.items():
            for u in rw:
                colrows[u].add(w)
        heap = [(len(rows[w]), w) for w in range(n)]
        heapq.heapify(heap)
        pivot_of = {}
        free_rows = set(range(n))
        free_cols = set(range(n))
        deferred = []
        while free_rows:
            if not heap:
                if not deferred:
                    raise RuntimeError("no unit pivot found (please report)")
                heap = [(len(rows[w]), w) for w in deferred if w in free_rows]
                heapq.heapify(heap)
                if all(not any(u in free_cols and unit(a) for u, a in rows[w].items()) for _, w in heap):
                    raise RuntimeError("no unit pivot found (please report)")
                deferred = []
                continue
            ln, w = heapq.heappop(heap)
            if w not in free_rows:
                continue
            if ln != len(rows[w]):
                heapq.heappush(heap, (len(rows[w]), w))
                continue
            u = next((u for u, a in rows[w].items() if u in free_cols and unit(a)), None)
            if u is None:
                deferred.append(w)
                continue
            (e, c), = rows[w][u].dict().items()
            inv = T({tuple(-x for x in e): 1 / c})
            rows[w] = {k: v * inv for k, v in rows[w].items()}
            aug[w] = aug[w] * inv
            rw = rows[w]
            aw = aug[w]
            for w2 in list(colrows[u]):
                if w2 == w:
                    continue
                r2 = rows[w2]
                f = r2.get(u)
                if not f:
                    continue
                for k, v in rw.items():
                    nv = r2.get(k, 0) - f * v
                    if nv:
                        if k not in r2:
                            colrows[k].add(w2)
                        r2[k] = nv
                    else:
                        if k in r2:
                            del r2[k]
                            colrows[k].discard(w2)
                if aw:
                    aug[w2] = aug[w2] - f * aw
                if w2 in free_rows:
                    heapq.heappush(heap, (len(r2), w2))
            pivot_of[u] = w
            free_rows.discard(w)
            free_cols.discard(u)
            if deferred:
                for w2 in deferred:
                    if w2 in free_rows:
                        heapq.heappush(heap, (len(rows[w2]), w2))
                deferred = []
        L = self.borel_ring
        out = {}
        for u in range(n):
            a = aug[pivot_of[u]]
            for e, c in a.dict().items():
                key = lam_e[u] + tuple(e)
                out[key] = out.get(key, 0) + c
        return L({e: c for e, c in out.items() if c})

    def _top_double(self):
        r"""Borel representative `\mathfrak G_{w_0}(X,Y)` of the point class at `w_0`."""
        if self._custom_top is not None:
            return self._custom_top
        if self._computed_top is None:
            top = self._closed_top()
            if top is None:
                order = self.root_data.weyl_group_order()
                if order > self.STEINBERG_LIMIT:
                    raise ValueError("the Steinberg construction requires |W| <= %d, got %d. "
                                     "Use Schubert or GKM classes, or supply a top with set_top_class()"
                                     % (self.STEINBERG_LIMIT, order))
                if self.W.parabolic:
                    top = self.flag.full_flag().k_theory(self.coordinates)._steinberg_top()
                else:
                    top = self._steinberg_top()
            self._computed_top = top
        return self._computed_top

    def set_top_class(self, f):
        """Set the G/B point representative used by this K-theory instance.

        Every Schubert coefficient is checked before the representative is installed.
        """
        f = self.borel_ring(f)
        longest = (-1,) * self.root_data.rank
        coeffs = self._full_coefficients(f)
        if next(coeffs, None) != (longest, self._one) or next(coeffs, None) is not None:
            raise ValueError("f does not represent the point class O_{w_0}")
        self._custom_top = f
        self._computed_top = None
        self._grothendieck.clear()

    def grothendieck_polynomial(self, w):
        r"""Borel representative of `O_w`.

        The unit and divisors have direct representatives. Other classes,
        or all classes for a user-specified top, follow right ascents from
        `w` to `w_0`, then apply the Demazure operators in reverse.
        """
        k = self._idx(w)
        rd = self.root_data
        if self._custom_top is None:
            if k == 0:
                return self.borel_ring.one()
            if self.W.lengths[k] == 1:
                i, = self.W.words[k]
                weight = self.coords.from_weight([int(j == i) for j in rd.index_set])
                exponent = tuple(-int(a) for a in weight) + tuple(int(a) for a in weight)
                return 1 - self.borel_ring({exponent: 1})
        # For an inverse chamber u^{-1}rho, its positive coordinates are
        # exactly the right ascents of u. This works directly on G/P words.
        chamber = (1,) * rd.rank
        for i in self.W.words[k]:
            chamber = rd.reflect_weight(rd.position[i], chamber)
        start = chamber
        path = []
        while chamber not in self._grothendieck:
            p = next((p for p, a in enumerate(chamber) if a > 0), None)
            if p is None:
                self._grothendieck[chamber] = self._top_double()
                break
            path.append(p)
            chamber = rd.reflect_weight(p, chamber)
        if path:
            terms = self._grothendieck[chamber].dict()
            for p in reversed(path):
                terms = self._demazure_dict(p, terms)
            self._grothendieck[start] = self.borel_ring(terms)
        return self._grothendieck[start]

    def grothendieck_polynomials(self):
        """Borel representatives indexed by all the words of this flag."""
        out = dict.fromkeys(self.W.words)
        for w in reversed(self.W.words):
            out[w] = self.grothendieck_polynomial(w)
        return out

    def schubert_to_borel(self, c):
        L = self.borel_ring
        m = self.m
        g = L.zero()
        for w, a in c.monomial_coefficients().items():
            g += L({(0,) * m + tuple(e): x for e, x in a.dict().items()}) * self.grothendieck_polynomial(w)
        return g

    # ------------------------------------------------------------------
    #  products, Euler characteristic, duality
    # ------------------------------------------------------------------
    def _product_on_basis(self, u, v):
        W = self.W
        ku, kv = W.index(u), W.index(v)
        if ku == 0 or kv == 0:
            return self.schubert_basis.monomial(v if ku == 0 else u)
        key = (ku, kv) if ku <= kv else (kv, ku)
        res = self._prod_cache.get(key)
        if res is None:
            if W.lengths[ku] < W.lengths[kv]:
                ku, kv = kv, ku
            f = {}
            for z in W.bruhat_upper_set(ku):
                if W.bruhat_le(kv, z):
                    val = self._psi_entry(ku, z) * self._psi_entry(kv, z)
                    if val:
                        f[z] = val
            res = self._schubert_from_dict(self._gkm_dict_to_schubert(f))
            self._prod_cache[key] = res
        return res

    def structure_constants(self, u, v):
        W = self.W
        c = self._product_on_basis(W.words[W.element(u)], W.words[W.element(v)])
        return dict(c.monomial_coefficients())

    def euler_characteristic(self, x):
        r"""`\chi` (push-forward to a point); `\chi(O_w)=1`."""
        c = self.to_schubert(x)
        return sum(c.monomial_coefficients().values(), self._zero)

    integral = euler_characteristic

    def is_gkm(self, g):
        W = self.W
        f = self._gkm_to_dict(self.to_gkm(g))
        for v in range(W.size):
            fv = f.get(v, self._zero)
            for u, b in W.gkm_neighbours(v):
                if u < v:
                    continue
                dlt = fv - f.get(u, self._zero)
                if dlt:
                    den = 1 - self._Ymono(self._root_vec(b.root))
                    if (dlt // den) * den != dlt:
                        return False
        return True

    def left_action(self, w, x):
        r"""Left action of `w\in W` (a word) in the GKM presentation:
        `(w\cdot f)(v)=w(f(w^{-1}v))`."""
        f = self._gkm_to_dict(self.to_gkm(x))
        W = self.W
        rd = self.root_data
        for p in reversed(rd.word_positions(w)):
            f = {W.left[p][v]: self._reflect_Y(p, a) for v, a in f.items()}
        return self._gkm_from_dict(f)

    def ideal_sheaf_class(self, w):
        r"""Boundary ideal sheaf of the opposite Schubert variety `X^w`.

        Its structure-sheaf coefficients are the Möbius function of the
        parabolic Bruhat poset. Deodhar's formula is evaluated by left
        descent (Stembridge, *A short derivation of the Möbius function for
        the Bruhat order*, Lemma 4.2 and Theorem 4.4).
        """
        W = self.W
        k = self._idx(w)
        coeffs = {k: 1}
        for v in range(k + 1, W.size):
            u, z = k, v
            while W.lengths[z] > W.lengths[u]:
                p, z = W.parent[z]
                pair = W.vectors[u][p]
                if pair == 0:  # s_p u lies in u W_J, outside W^J
                    break
                if pair < 0:
                    u = W.left[p][u]
            else:
                if z == u:
                    coeffs[v] = (-1) ** (W.lengths[v] - W.lengths[k])
        return self._schubert_from_dict(coeffs)

    def first_chern_class(self, lam, side='x'):
        r"""K-theoretic first Chern class `1-X^{-\lambda}` or `1-Y^{-\lambda}`.

        Give an integral weight in fundamental-weight coordinates or the
        label of a fundamental weight. A line bundle on `G/P` requires
        a weight fixed by the Levi Weyl group.
        """
        if side not in ('x', 'y'):
            raise ValueError("side must be 'x' or 'y'")
        rd = self.root_data
        if lam in ZZ:
            if lam not in rd.position:
                raise ValueError("unknown fundamental-weight label %s" % lam)
            lam = tuple(int(i == lam) for i in rd.index_set)
        try:
            lam = tuple(lam)
        except TypeError:
            raise ValueError("expected a fundamental-weight label or an integral weight") from None
        if len(lam) != rd.rank or any(c not in ZZ for c in lam):
            raise ValueError("expected integral fundamental-weight coordinates of length %s" % rd.rank)
        if side == 'x' and any(lam[rd.position[i]] for i in self.W.parabolic):
            raise ValueError("the weight does not define a line bundle on G/P")
        v = tuple(-int(c) for c in self.coords.from_weight(lam))
        zeros = (0,) * self.m
        exponent = v + zeros if side == 'x' else zeros + v
        return 1 - self.borel_ring({exponent: 1})

    def tangent_class(self):
        r"""`\lambda_{-1}(T^*G/P)=\prod_{\beta\in\Phi^+\setminus\Phi_P^+}(1-X^{-\beta})`."""
        m = self.m
        L = self.borel_ring
        f = L.one()
        for c in self.flag.relative_positive_roots():
            exponent = tuple(-a for a in self._root_vec(c)) + (0,) * m
            f *= 1 - L({exponent: 1})
        return f

    def dual(self, f):
        """Dualize a class in its given presentation by inverting characters."""
        def invert(poly):
            return poly.parent()({tuple(-a for a in e): c for e, c in poly.dict().items()})

        kind = self._kind(f)
        if kind == 'borel':
            return invert(self._parabolic_polynomial(f))
        values = self._gkm_to_dict(self.to_gkm(f))
        dual = self._gkm_from_dict({v: invert(c) for v, c in values.items()})
        return self.gkm_to_schubert(dual) if kind == 'schubert' else dual

    def to_xy(self, f):
        r"""Rewrite ``f`` in the Grothendieck variables `x_i=1-X_i^{-1}`, `y_i=1-Y_i`
        (only possible if ``X`` occurs with non-positive and ``Y`` with non-negative
        exponents).  Type `A` gives Lascoux--Schuetzenberger's double Grothendieck
        polynomials (Maple ``optypeK='x'``)."""
        from sage.all import PolynomialRing
        m = self.m
        R = PolynomialRing(QQ, 2 * m, ['x%d' % (k + 1) for k in range(m)] + ['y%d' % (k + 1) for k in range(m)])
        x = R.gens()[:m]
        y = R.gens()[m:]
        res = R.zero()
        for e, c in self.borel_ring(f).dict().items():
            if any(a > 0 for a in e[:m]) or any(a < 0 for a in e[m:]):
                raise ValueError("cannot be written in Grothendieck variables")
            res += c * prod(((1 - x[k]) ** (-e[k]) for k in range(m)), R.one()) \
                * prod(((1 - y[k]) ** e[m + k] for k in range(m)), R.one())
        return res

    def forget(self, x):
        r"""Non-equivariant limit ``Y = 1``: dict ``word -> rational``."""
        c = self.to_schubert(x)
        out = {}
        m = self.m
        for w, a in c.monomial_coefficients().items():
            v = sum(a.dict().values())
            if v:
                out[w] = QQ(v)
        return out

    def clear_cache(self):
        self._psi.clear()
        self._prod_cache.clear()
        self._mono_cache.clear()
        self._mat_cache.clear()
        self._rdesc.clear()
        self._grothendieck.clear()
        self._computed_top = None


def vector_ZZ(t):
    from sage.all import vector
    return vector(ZZ, t)
