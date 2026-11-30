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

Type `A_n` (``'e'`` coordinates) gives the double Grothendieck polynomials
`\mathfrak G_{w_0}=\prod_{i+j\le n+1}(1-Y_j/X_i)` (``x_i=1-X_i^{-1}``, ``y_j=1-Y_j``
recovers Lascoux--Schuetzenberger's `\prod(x_i+y_j-x_iy_j)`).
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
        sage: O(1) * O(2)
        O[1,2] + O[2,1] - O[1,2,1]
    """

    def __hash__(self):
        return id(self)

    def __eq__(self, other):
        return self is other

    def __ne__(self, other):
        return self is not other

    def __init__(self, flag):
        self.flag = flag
        self.W = flag.weyl
        rd = self.root_data = flag.root_data
        coords = rd.coordinates(flag.coordinates)
        self.coords = coords
        m = coords.dimension
        self.m = m
        r = rd.rank
        mats = []
        for p in range(r):
            S = coords.reflection[p]
            if any(x not in ZZ for x in S.list()):
                raise ValueError("the %s-lattice is not W-stable; use coordinates='w' for K-theory"
                                 % coords.name)
            mats.append(matrix(ZZ, S))
        self._refl = mats
        self._pair = [[int(x) for x in coords.pairing.row(p)] for p in range(r)]
        if any(x not in ZZ for row in coords.pairing.rows() for x in row):
            raise ValueError("non-integral pairing; use coordinates='w' for K-theory")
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
        p = self.root_data.position[int(i)]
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
        for i in reversed(tuple(w)):
            d = self._demazure_dict(self.root_data.position[int(i)], d)
        return self.borel_ring(d)

    def reflect_x(self, i, f):
        """`s_i` acting on the ``X`` variables."""
        p = self.root_data.position[int(i)]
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
        if lw > lv or (lw == lv and w != v):
            val = self._zero
        elif lv == 0:
            val = self._one
        elif lw > 0 and not W.bruhat_le(w, v):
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
            x = self.borel_to_gkm(x)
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
            return self.borel_ring(x)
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
        lengths = W.lengths
        r = {k: v for k, v in r.items() if v}
        res = {}
        while r:
            v = min(r, key=lambda k: (lengths[k], k))
            d = self._psi_entry(v, v)
            q = r[v] // d
            if q * d != r[v]:
                raise ValueError("not a GKM class at %s" % (W.words[v],))
            res[v] = q
            for u in W.bruhat_upper_set(v):
                x = self._psi_entry(v, u)
                if not x:
                    continue
                val = r.get(u, 0) - q * x
                if val:
                    r[u] = val
                else:
                    r.pop(u, None)
        return res

    def localize(self, f, v):
        """Restriction of a Borel Laurent polynomial to the fixed point ``v``."""
        return self._localize_dict(self.borel_ring(f).dict(), self._idx(v))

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
        d = self.borel_ring(f).dict()
        out = {}
        for k in range(self.W.size):
            val = self._localize_dict(d, k)
            if val:
                out[k] = val
        return self._gkm_from_dict(out)

    def borel_to_schubert(self, f):
        return self.gkm_to_schubert(self.borel_to_gkm(f))

    # Schubert -> Borel via double Grothendieck polynomials -------------
    def _top_double(self):
        F = self.flag.full_flag()
        T = F._cache.get('k_double_top')
        if T is not None:
            return T
        typ, n = F._type()
        if self.coords.name != 'e' or typ not in ('A', 'C'):
            raise NotImplementedError("double Grothendieck polynomials are implemented for types A and C "
                                      "in 'e' coordinates; use set_top_class() otherwise")
        L = self.borel_ring
        m = self.m
        X = L.gens()[:m]
        Y = L.gens()[m:]
        if typ == 'A':
            T = prod((1 - Y[j] / X[i] for i in range(n) for j in range(n - i)), L.one())
        else:
            T = prod((1 - Y[j] / X[i] for i in range(n) for j in range(i, n)), L.one())
            T *= prod((1 - 1 / (X[i] * Y[j]) for i in range(n) for j in range(i + 1, n)), L.one())
        F._cache['k_double_top'] = T
        return T

    def set_top_class(self, f):
        """Use the Borel Laurent polynomial ``f`` as the double Grothendieck polynomial of the
        point class (it must localise to the point class at `w_0`)."""
        F = self.flag.full_flag()
        F._cache['k_double_top'] = F.k_theory().borel_ring(f)
        F._cache.pop('k_double', None)

    def _double_dicts(self):
        F = self.flag.full_flag()
        D = F._cache.get('k_double')
        if D is not None:
            return D
        K = F.k_theory()
        W = F.weyl
        top = K._top_double().dict()
        D = {W.longest: top}
        for l in range(W.max_length, 0, -1):
            for k in W.level(l):
                g = D.get(k)
                if g is None:
                    continue
                for j in W.right_descents(k):
                    u = W.right_multiply(k, j)
                    if u not in D:
                        D[u] = K._demazure_dict(j, g)
        F._cache['k_double'] = D
        return D

    def grothendieck_polynomial(self, w):
        r"""Double Grothendieck polynomial: a Borel representative of `O_w`."""
        D = self._double_dicts()
        W = self.W
        k = self._idx(w)
        if W.parabolic:
            k = self.flag.full_flag().weyl.index(W.words[k])
        return self.borel_ring(D[k])

    def grothendieck_polynomials(self):
        return {w: self.grothendieck_polynomial(w) for w in self.W.words}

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
        key = (ku, kv) if ku <= kv else (kv, ku)
        res = self._prod_cache.get(key)
        if res is None:
            up_v = set(W.bruhat_upper_set(kv))
            f = {}
            for z in W.bruhat_upper_set(ku):
                if z in up_v:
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
        for i in reversed(tuple(w)):
            p = rd.position[int(i)]
            S = self._refl[p]
            g = {}
            for v in range(W.size):
                a = f.get(W.left[p][v])
                if a:
                    g[v] = self.base_ring({tuple(int(t) for t in S * vector_ZZ(tuple(e))): c
                                           for e, c in a.dict().items()})
            f = g
        return self._gkm_from_dict(f)

    def ideal_sheaf_class(self, w):
        r"""`[\mathcal I_{\partial X^w}]=\sum_{v\ge w}(-1)^{\ell(v)-\ell(w)}O_v`."""
        W = self.W
        k = self._idx(w)
        return self._schubert_from_dict({v: (-1) ** (W.lengths[v] - W.lengths[k])
                                         for v in W.bruhat_upper_set(k)})

    def first_chern_class(self, lam, side='x'):
        r"""K-theoretic first Chern class `1-X^{-\lambda}` of `L_\lambda` (``side='x'``) or
        `1-Y^{-\lambda}`; ``lam`` in weight coordinates or a node label (Maple ``c_K``)."""
        rd = self.root_data
        if isinstance(lam, int) or lam in ZZ:
            p = rd.position[int(lam)]
            lam = [1 if q == p else 0 for q in range(rd.rank)]
        v = [int(c) for c in self.coords.from_weight(lam)]
        m = self.m
        e = tuple(-c for c in v) + (0,) * m if side == 'x' else (0,) * m + tuple(-c for c in v)
        return 1 - self.borel_ring({e: 1})

    def tangent_class(self):
        r"""`\lambda_{-1}(T^*G/P)=\prod_{\beta\in\Phi^+\setminus\Phi_P^+}(1-X^{\beta})`
        in the Borel presentation (Maple ``tangentK``)."""
        m = self.m
        L = self.borel_ring
        f = L.one()
        for c in self.flag.relative_positive_roots():
            f *= 1 - L({self._root_vec(c) + (0,) * m: 1})
        return f

    def dual(self, f):
        """Class of the dual bundle: ``X -> X^-1``, ``Y -> Y^-1`` (Maple ``dual``)."""
        return self.borel_ring({tuple(-a for a in e): c for e, c in self.borel_ring(f).dict().items()})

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


def vector_ZZ(t):
    from sage.all import vector
    return vector(ZZ, t)
