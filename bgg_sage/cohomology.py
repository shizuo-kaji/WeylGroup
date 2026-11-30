r"""
Ordinary and `T`-equivariant cohomology of `G/P` in three presentations.

* **Borel presentation** -- polynomials.  Ordinary: `H^*(G/P)=\QQ[x]^{W_P}/(\QQ[x]^W_+)`;
  equivariant: `H_T^*(G/P)=\QQ[x]^{W_P}\otimes_{\QQ[x]^W}\QQ[y]`.  Here ``x_k`` and ``y_k``
  both denote the ``k``-th basis vector of the chosen coordinate system of `\mathfrak t^*`;
  ``x`` lives on `G/P` (first Chern classes of line bundles), ``y`` on `BT`.
* **Schubert presentation** -- the basis of Schubert classes `X_w` (`w\in W^P`),
  coefficients in `\QQ` resp. `S=\QQ[y]`.
* **GKM presentation** -- (equivariant only) functions `W^P\to S` (restrictions to the
  `T`-fixed points) satisfying the GKM condition.

Conventions (standard ones; Sage/Bourbaki roots):

* `\partial_i f = (f - s_i f)/\alpha_i` acting on ``x``; `S_w=\partial_{w^{-1}w_0}S_{w_0}`;
  `\partial_i X_w = X_{ws_i}` if `ws_i<w`, else `0`.
* the Borel map sends a weight `\lambda` to `c_1(L_\lambda)`, and `\omega_i\mapsto X_{s_i}`.
* localisation: `f(x,y)|_v = f(v(y), y)`.  Hence `X_{s_i}|_v = v\omega_i-\omega_i` and
  `X_w|_w=\prod_{\beta>0,\,w^{-1}\beta<0}(-\beta)`; the tangent weights at `v\in W^P` are
  `v(\Phi^+\setminus\Phi_P^+)`.
* type `A_n` in ``'e'`` coordinates gives exactly the Lascoux--Schuetzenberger
  (double) Schubert polynomials `\mathfrak S_w(x;y)`, `\mathfrak S_{w_0}=\prod_{i+j\le n+1}(x_i-y_j)`.
"""

from collections import defaultdict

from sage.all import QQ, ZZ, SageObject, Algebras, matrix, prod, factorial, vector
from sage.combinat.free_module import CombinatorialFreeModule
from sage.structure.element import Element as _SageElement
from sage.rings.polynomial.multi_polynomial import MPolynomial


def _wstr(w):
    return ','.join(str(i) for i in w)


# ======================================================================
#  Parents for the Schubert and GKM presentations
# ======================================================================

class SchubertBasis(CombinatorialFreeModule):
    r"""The Schubert presentation: free module with basis `X_w` (`w\in W^P`)."""

    def __init__(self, owner, base_ring, prefix='X'):
        self._owner = owner
        CombinatorialFreeModule.__init__(
            self, base_ring, owner.W.words, prefix=prefix,
            category=Algebras(base_ring).Commutative().WithBasis())

    def _repr_(self):
        return "Schubert presentation of %s" % (self._owner,)

    def _repr_term(self, w):
        return '%s[%s]' % (self.prefix(), _wstr(w))

    def _latex_term(self, w):
        return '%s_{%s}' % (self.prefix(), ''.join(str(i) for i in w) or 'e')

    def one_basis(self):
        return ()

    def product_on_basis(self, u, v):
        return self._owner._product_on_basis(u, v)

    def _element_constructor_(self, x):
        o = self._owner
        if isinstance(x, _SageElement) and x.parent() is self:
            return x
        if isinstance(x, (tuple, list)) and all(isinstance(i, int) or i in ZZ for i in x):
            return self.monomial(o.W.words[o.W.element(tuple(int(i) for i in x))])
        return o.to_schubert(x)

    def __getitem__(self, w):
        return self(tuple(w) if not isinstance(w, int) else (w,))

    class Element(CombinatorialFreeModule.Element):
        def to_schubert(self):
            return self

        def to_gkm(self):
            """GKM presentation (equivariant cohomology only)."""
            return self.parent()._owner.to_gkm(self)

        def to_borel(self):
            """A Borel representative (a polynomial)."""
            return self.parent()._owner.to_borel(self)

        def integral(self):
            """Push-forward to a point."""
            return self.parent()._owner.integral(self)

        def forget(self):
            """Non-equivariant limit ``y -> 0`` (equivariant cohomology only)."""
            return self.parent()._owner.forget(self)

        def schubert_coefficients(self):
            """Dict ``word -> coefficient``."""
            return dict(self.monomial_coefficients())


class GKMSpace(CombinatorialFreeModule):
    r"""The GKM presentation: functions on the fixed points `W^P`, pointwise product.
    ``pt[v]`` denotes the indicator function of the fixed point `v`."""

    def __init__(self, owner, base_ring):
        self._owner = owner
        CombinatorialFreeModule.__init__(
            self, base_ring, owner.W.words, prefix='pt',
            category=Algebras(base_ring).Commutative().WithBasis())

    def _repr_(self):
        return "GKM presentation of %s" % (self._owner,)

    def _repr_term(self, w):
        return 'pt[%s]' % _wstr(w)

    def product_on_basis(self, u, v):
        return self.monomial(u) if u == v else self.zero()

    def one(self):
        try:
            return self._one
        except AttributeError:
            self._one = self.sum_of_monomials(self._owner.W.words)
            return self._one

    def _element_constructor_(self, x):
        o = self._owner
        if isinstance(x, _SageElement) and x.parent() is self:
            return x
        if isinstance(x, dict):
            W = o.W
            return self._from_dict({W.words[W.element(k)]: self.base_ring()(c) for k, c in x.items()},
                                   remove_zeros=True)
        if isinstance(x, (list, tuple)) and len(x) == o.W.size and not all(isinstance(i, int) for i in x):
            return self._from_dict({w: self.base_ring()(c) for w, c in zip(o.W.words, x)},
                                   remove_zeros=True)
        return o.to_gkm(x)

    class Element(CombinatorialFreeModule.Element):
        def __call__(self, v):
            """Value at the fixed point ``v`` (a word)."""
            P = self.parent()
            W = P._owner.W
            return self.coefficient(W.words[W.element(v)])

        def to_gkm(self):
            return self

        def to_schubert(self):
            return self.parent()._owner.to_schubert(self)

        def to_borel(self):
            return self.parent()._owner.to_borel(self)

        def integral(self):
            return self.parent()._owner.integral(self)

        def is_gkm(self):
            return self.parent()._owner.is_gkm(self)

        def values(self):
            """List of values in the order of ``W.words``."""
            W = self.parent()._owner.W
            d = self.monomial_coefficients()
            z = self.base_ring().zero()
            return [d.get(w, z) for w in W.words]


# ======================================================================
#  Common machinery
# ======================================================================

class _CohomologyBase(SageObject):

    def __hash__(self):
        return id(self)

    def __eq__(self, other):
        return self is other

    def __ne__(self, other):
        return self is not other

    def __init__(self, flag, equivariant):
        self.flag = flag
        self.W = flag.weyl
        self.root_data = flag.root_data
        self.poly = flag._framework(equivariant)
        self.base_ring = self.poly.S
        self.borel_ring = self.poly.R
        self.schubert_basis = SchubertBasis(self, self.base_ring, 'X')
        self._prod_cache = {}

    # -- helpers --------------------------------------------------------
    def _idx(self, w):
        return self.W.element(w)

    def _word(self, k):
        return self.W.words[k]

    def _schubert_from_dict(self, d):
        W = self.W
        return self.schubert_basis._from_dict({W.words[k]: c for k, c in d.items()}, remove_zeros=True)

    def _schubert_to_dict(self, c):
        W = self.W
        return {W.index(w): a for w, a in c.monomial_coefficients().items()}

    def schubert_class(self, w):
        """The Schubert class `X_w` (Schubert presentation)."""
        return self.schubert_basis.monomial(self._word(self._idx(w)))

    X = schubert_class

    def gens(self):
        """Variables of the Borel ring."""
        return self.borel_ring.gens()

    def dimension(self):
        return self.W.max_length

    # -- Borel side helpers ---------------------------------------------
    def divided_difference(self, i, f):
        r"""`\partial_i f=(f-s_if)/\alpha_i` on the ``x`` variables of a Borel polynomial."""
        p = self.root_data.position[int(i)]
        P = self.poly
        return P.to_user(P.ddx(p, P.to_internal(f)))

    def reflect_x(self, i, f):
        """`s_i` acting on the ``x`` variables of a Borel polynomial."""
        p = self.root_data.position[int(i)]
        P = self.poly
        return P.to_user(P.reflect_x(p, P.to_internal(f)))

    def apply_divided_differences(self, w, f):
        r"""`\partial_w f = \partial_{b_1}\cdots\partial_{b_k} f` for a word ``w = (b_1..b_k)``."""
        P = self.poly
        g = P.to_internal(f)
        for i in reversed(tuple(w)):
            g = P.ddx(self.root_data.position[int(i)], g)
        return P.to_user(g)

    def weight(self, lam, side='x'):
        """A weight (weight coordinates, or a node label ``i`` for `\\omega_i`) as a
        linear polynomial on the ``x`` or ``y`` side."""
        lam = self._as_weight(lam)
        vec = self.poly.user.from_weight(lam)
        if side == 'x':
            return sum((c * g for c, g in zip(vec, self.poly.x)), self.borel_ring.zero())
        return self.borel_ring(self.poly.lin_user(vec)) if self.poly.equivariant else None

    def root(self, c, side='x'):
        """A root given by root coordinates (or a node label for a simple root)."""
        if isinstance(c, int) or c in ZZ:
            c = [1 if p == self.root_data.position[int(c)] else 0 for p in range(self.root_data.rank)]
        vec = self.poly.user.from_root(c)
        if side == 'x':
            return sum((a * g for a, g in zip(vec, self.poly.x)), self.borel_ring.zero())
        return self.borel_ring(self.poly.lin_user(vec))

    def _as_weight(self, lam):
        rd = self.root_data
        if isinstance(lam, int) or lam in ZZ:
            p = rd.position[int(lam)]
            return tuple(1 if q == p else 0 for q in range(rd.rank))
        return tuple(lam)

    def gradient(self, f, G):
        r"""Apply ``G`` to ``f`` as a constant-coefficient differential operator,
        `x_k\mapsto\partial/\partial x_k` (Maple ``grad``)."""
        R = self.borel_ring
        f = R(f)
        res = R.zero()
        gens = R.gens()
        for e, c in R(G).dict().items():
            args = []
            for k, a in enumerate(e):
                if a:
                    args += [gens[k], a]
            res += c * (f.derivative(*args) if args else f)
        return res

    def hessian(self, f, U):
        """Matrix ``(gradient(f, U_i U_j))`` (Maple ``hess``)."""
        R = self.borel_ring
        return matrix(R, [[self.gradient(f, R(a) * R(b)) for b in U] for a in U])

    def is_invariant(self, f):
        """True iff the Borel polynomial ``f`` is `W_P`-invariant in ``x``."""
        P = self.poly
        g = P.to_internal(f)
        return all(not P.ddx(self.root_data.position[j], g) for j in self.W.parabolic)

    # -- single Schubert polynomials (computed on G/B) ---------------------
    def _single_internal_GB(self):
        """dict full-index -> internal single Schubert polynomial (G/B, cached on flag)."""
        return self.flag._single_schubert_internal()

    def single_schubert_polynomial(self, w):
        """Single Schubert polynomial `S_w(x)` (ordinary Borel ring, user coordinates)."""
        return self.flag.cohomology().schubert_polynomial(w)

    # -- structure constants ---------------------------------------------
    def _product_on_basis(self, u, v):
        W = self.W
        ku, kv = W.index(u), W.index(v)
        key = (ku, kv) if ku <= kv else (kv, ku)
        res = self._prod_cache.get(key)
        if res is None:
            res = self._schubert_from_dict(self._structure_constants(ku, kv))
            self._prod_cache[key] = res
        return res

    def structure_constants(self, u, v):
        r"""Dict ``w -> c_{uv}^w`` with `X_uX_v=\sum_w c_{uv}^w X_w`."""
        c = self._product_on_basis(self._word(self._idx(u)), self._word(self._idx(v)))
        return dict(c.monomial_coefficients())

    def structure_constant(self, u, v, w):
        return self.structure_constants(u, v).get(self._word(self._idx(w)), self.base_ring.zero())

    def chevalley(self, i, w):
        r"""Chevalley formula: `X_{s_i}\cdot X_w` (``i`` a node label not in `P`)."""
        if int(i) in self.W.parabolic:
            raise ValueError("s_%s is not in W^P" % (i,))
        vec = self.poly.user.from_weight(self._as_weight(int(i)))
        res = self._multiply_by_vector(vec, self._idx(w))
        if self.poly.equivariant:
            res = res - self.poly.lin_user(vec) * self.schubert_class(w)
        return res

    def multiply_by_weight(self, lam, w):
        r"""`c_1(L_\lambda)\cdot X_w` (equivariant: `\lambda(x)\cdot X_w`), via the
        Chevalley formula `(w\lambda)(y)X_w+\sum_{\gamma>0,\ s_\gamma w\gtrdot w}
        \langle w\lambda,\gamma^\vee\rangle X_{s_\gamma w}`.

        ``lam`` is a weight in weight coordinates (or a node label ``i`` for `\omega_i`);
        in ``'e'`` coordinates `\omega_i` is Sage's ambient fundamental weight."""
        vec = self.poly.user.from_weight(self._as_weight(lam))
        return self._multiply_by_vector(vec, self._idx(w))

    def multiply_by_root(self, c, w):
        """`c_1(L_\\beta)\\cdot X_w` for a root given in root coordinates."""
        return self._multiply_by_vector(self.poly.user.from_root(c), self._idx(w))

    def _multiply_by_vector(self, vec, k):
        W = self.W
        rd = self.root_data
        P = self.poly
        lam = P.user.to_weight(vec)
        for j in W.parabolic:
            if lam[rd.position[j]]:
                raise ValueError("the weight must be W_P-invariant")
        d = {}
        wvec = P.element_matrix(W, k) * vec
        wl = tuple(P.user.to_weight(wvec))
        if P.equivariant:
            c0 = P.lin_user(wvec)
            if c0:
                d[k] = c0
        for u, b in W.upper_covers(k):
            c = sum(x * y for x, y in zip(wl, b.coroot))
            if c:
                d[u] = d.get(u, 0) + c
        return self._schubert_from_dict(d)

    def _repr_(self):
        return self._name() + " of " + repr(self.flag)


# ======================================================================
#  Equivariant cohomology
# ======================================================================

class EquivariantCohomology(_CohomologyBase):
    r"""`H_T^*(G/P;\QQ)` with its Borel, Schubert and GKM presentations.

    EXAMPLES::

        sage: from bgg_sage import FlagManifold
        sage: HT = FlagManifold('A2').equivariant_cohomology()
        sage: X = HT.schubert_class
        sage: X(1)*X(2)
        X[1,2] + X[2,1]
        sage: X(1)*X(1)
        -(y1-y2)*X[1] + X[2,1]
        sage: X(1).to_gkm()
        -(y1-y2)*pt[1] - (y1-y2)*pt[1,2] - (y1-y3)*pt[1,2,1] - (y1-y3)*pt[2,1]
        sage: x1, x2, x3, y1, y2, y3 = HT.borel_ring.gens()
        sage: c = HT.to_schubert(x1^2); c
        y1^2*X[] + (y1+y2)*X[1] + X[2,1]
        sage: c.to_gkm()
        y1^2*pt[] + y2^2*pt[1] + y2^2*pt[1,2] + y3^2*pt[1,2,1] + y1^2*pt[2] + y3^2*pt[2,1]
        sage: c.to_borel()
        x1^2
    """

    def __init__(self, flag):
        _CohomologyBase.__init__(self, flag, True)
        self.gkm_space = GKMSpace(self, self.base_ring)
        self._xi = {}
        self._rdesc = {}
        self._zero = self.base_ring.zero()
        self._one = self.base_ring.one()
        self._euler = {}

    def _name(self):
        return "Equivariant cohomology"

    # ------------------------------------------------------------------
    #  localisations of Schubert classes (Billey's formula, recursive form)
    # ------------------------------------------------------------------
    def _right_descent_set(self, k):
        s = self._rdesc.get(k)
        if s is None:
            s = frozenset(self.W.right_descents(k))
            self._rdesc[k] = s
        return s

    def xi(self, w, v):
        r"""`X_w|_v` -- the restriction of the Schubert class `X_w` to the fixed point `v`."""
        return self._xi_entry(self._idx(w), self._idx(v))

    localization = xi

    def _xi_entry(self, w, v):
        key = (w, v)
        cache = self._xi
        val = cache.get(key)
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
            #   X_w|_v = s_p(X_w|_v1) - alpha_p * s_p(X_{s_p w}|_v1)   if s_p w < w
            p, v1 = W.parent[v]
            P = self.poly
            val = P.reflect_y(p, self._xi_entry(w, v1))
            if W.vectors[w][p] < 0:
                val = val - self._alpha_y(p) * P.reflect_y(p, self._xi_entry(W.left[p][w], v1))
        else:
            # right recursion: v = v1 s_j, j = last letter of the canonical word of v
            #   X_w|_v = X_w|_v1 - v1(alpha_j) * X_{w s_j}|_v1   if w s_j < w
            word = W.words[v]
            j = self.root_data.position[word[-1]]
            v1 = W._word_index[word[:-1]]
            val = self._xi_entry(w, v1)
            if j in self._right_descent_set(w):
                gamma = self.poly.lin_root(W.root_image(v1, j))
                val = val - gamma * self._xi_entry(W.right_multiply(w, j), v1)
        cache[key] = val
        return val

    def _alpha_y(self, p):
        r = self.root_data.rank
        return self.poly.lin_root(tuple(1 if q == p else 0 for q in range(r)))

    def gkm_class(self, w):
        """GKM presentation of the Schubert class `X_w`."""
        return self.to_gkm(self.schubert_class(w))

    def _gkm_dict_of_class(self, k, max_length=None):
        W = self.W
        out = {}
        for v in W.bruhat_upper_set(k, max_length):
            x = self._xi_entry(k, v)
            if x:
                out[v] = x
        return out

    def euler_class(self, v):
        r"""Equivariant Euler class of the tangent space at the fixed point `v`:
        `\prod_{\beta\in\Phi^+\setminus\Phi_P^+} v(\beta)`."""
        return self._euler_k(self._idx(v))

    def _euler_k(self, k):
        e = self._euler.get(k)
        if e is None:
            W = self.W
            J = set(W.parabolic)
            rd = self.root_data
            e = self._one
            for b in rd.positive_roots:
                if all(c == 0 or rd.index_set[q] in J for q, c in enumerate(b.root)):
                    continue
                e = e * self.poly.lin_root(W.apply_to_root(k, b.root))
            self._euler[k] = e
        return e

    # ------------------------------------------------------------------
    #  conversions
    # ------------------------------------------------------------------
    def _kind(self, x):
        if isinstance(x, _SageElement):
            P = x.parent()
            if P is self.schubert_basis:
                return 'schubert'
            if P is self.gkm_space:
                return 'gkm'
        return 'borel'

    def to_schubert(self, x):
        """Convert ``x`` (Borel polynomial, GKM element or Schubert element) to the
        Schubert presentation."""
        k = self._kind(x)
        if k == 'schubert':
            return x
        if k == 'gkm':
            return self.gkm_to_schubert(x)
        return self.borel_to_schubert(x)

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

    # Schubert <-> GKM ---------------------------------------------------
    def schubert_to_gkm(self, c, max_length=None):
        d = self._schubert_to_dict(c)
        f = {}
        W = self.W
        for w, a in d.items():
            for v in W.bruhat_upper_set(w, max_length):
                x = self._xi_entry(w, v)
                if x:
                    f[v] = f.get(v, 0) + a * x
        return self._gkm_from_dict(f)

    def _gkm_from_dict(self, f):
        W = self.W
        return self.gkm_space._from_dict({W.words[k]: c for k, c in f.items()}, remove_zeros=True)

    def _gkm_to_dict(self, g):
        W = self.W
        return {W.index(w): a for w, a in g.monomial_coefficients().items()}

    def gkm_to_schubert(self, g, max_length=None):
        """GKM -> Schubert by upper triangularity (raises if ``g`` is not a GKM class)."""
        return self._schubert_from_dict(self._gkm_dict_to_schubert(self._gkm_to_dict(g), max_length))

    def _gkm_dict_to_schubert(self, r, max_length=None):
        W = self.W
        lengths = W.lengths
        r = {k: v for k, v in r.items() if v}
        res = {}
        while r:
            v = min(r, key=lambda k: (lengths[k], k))
            if max_length is not None and lengths[v] > max_length:
                break
            q, rem = r[v].quo_rem(self._xi_entry(v, v))
            if rem:
                raise ValueError("not a GKM class: value at %s is not divisible by X_w|_w"
                                 % (W.words[v],))
            res[v] = q
            for u in W.bruhat_upper_set(v, max_length):
                x = self._xi_entry(v, u)
                if not x:
                    continue
                val = r.get(u, 0) - q * x
                if val:
                    r[u] = val
                else:
                    r.pop(u, None)
        return res

    # Borel -> GKM / Schubert ----------------------------------------------
    def borel_to_gkm(self, f):
        """Localise a Borel polynomial at all fixed points: `f\\mapsto (f(v(y),y))_v`."""
        P = self.poly
        f = self.borel_ring(f)
        W = self.W
        g = None
        out = {}
        for k in range(W.size):
            if P.signed_permutation(W, k) is not None:
                val = P.localize_user(f, W, k)
            else:
                if g is None:
                    g = P.to_internal(f)
                val = P.localize_internal(g, W, k)
            if val:
                out[k] = val
        return self._gkm_from_dict(out)

    def localize(self, f, v):
        """Restriction of a Borel polynomial to the fixed point ``v``."""
        return self.poly.localize_user(self.borel_ring(f), self.W, self._idx(v))

    def borel_to_schubert(self, f, check=False):
        r"""Borel -> Schubert: `f=\sum_w (\partial_w f)|_{x=y} X_w`."""
        P = self.poly
        g = P.to_internal(f)
        if check and not all(not P.ddx(self.root_data.position[j], g) for j in self.W.parabolic):
            raise ValueError("the polynomial is not W_P-invariant")
        return self._schubert_from_dict(self._borel_internal_to_dict(g))

    def _borel_internal_to_dict(self, g):
        P = self.poly
        W = self.W
        res = {}
        c0 = P.at_identity(g)
        if c0:
            res[0] = c0
        prev = {0: g}
        for l in range(1, W.max_length + 1):
            cur = {}
            for k in W.level(l):
                p, kp = W.parent[k]
                h = prev.get(kp)
                if h is None:
                    continue
                h = P.ddx(p, h)
                if h:
                    cur[k] = h
                    c = P.at_identity(h)
                    if c:
                        res[k] = c
            if not cur:
                break
            prev = cur
        return res

    # Schubert -> Borel ---------------------------------------------------------
    def double_schubert_polynomial(self, w):
        r"""Double Schubert polynomial `\mathfrak S_w(x,y)`: a Borel representative of `X_w`."""
        return self.poly.to_user(self._double_internal(self._idx(w)))

    def double_schubert_polynomials(self):
        """Dict ``word -> double Schubert polynomial`` for all `w\\in W^P`."""
        return {self.W.words[k]: self.poly.to_user(self._double_internal(k)) for k in range(self.W.size)}

    def _double_internal(self, k):
        D = self.flag._double_schubert_internal()
        W = self.W
        if not W.parabolic:
            return D[k]
        full = self.flag.full_flag().weyl
        return D[full.index(W.words[k])]

    def schubert_to_borel(self, c):
        R = self.poly.Ri
        g = R.zero()
        for k, a in self._schubert_to_dict(c).items():
            g += self.poly.embed_y(a) * self._double_internal(k)
        return self.poly.to_user(g)

    def gkm_to_borel(self, g):
        return self.schubert_to_borel(self.gkm_to_schubert(g))

    # ------------------------------------------------------------------
    #  products
    # ------------------------------------------------------------------
    def _structure_constants(self, ku, kv):
        W = self.W
        L = W.lengths[ku] + W.lengths[kv]
        up_u = W.bruhat_upper_set(ku, L)
        up_v = set(W.bruhat_upper_set(kv, L))
        f = {}
        for z in up_u:
            if z in up_v:
                val = self._xi_entry(ku, z) * self._xi_entry(kv, z)
                if val:
                    f[z] = val
        return self._gkm_dict_to_schubert(f, max_length=L)

    def product(self, a, b):
        """Product of two classes given in any presentation (result: Schubert)."""
        return self.to_schubert(a) * self.to_schubert(b)

    # ------------------------------------------------------------------
    #  exact numerical localisation (for ordinary structure constants)
    # ------------------------------------------------------------------
    def _numeric_point(self):
        r"""A regular point `z_0` (``alpha_i(z_0) = 1`` for all `i`), as values of ``y``."""
        z = getattr(self, '_z0', None)
        if z is None:
            rd = self.root_data
            user = self.poly.user
            A = matrix(QQ, [list(user.from_root([1 if q == p else 0 for q in range(rd.rank)]))
                            for p in range(rd.rank)])
            z = A.solve_right(vector(QQ, [1] * rd.rank))
            self._z0 = z
            self._ST = [S.transpose() for S in user.reflection]
            self._arows = [A.row(p) for p in range(rd.rank)]
            self._numcols = {}
        return z

    def _num_column(self, v):
        r"""``{w: X_w|_v (z_0)}`` -- the localisations at `v` evaluated at `z_0` (exact
        rationals), via `X_w|_{s_iv}(z)=X_w|_v(s_iz)-\alpha_i(z)X_{s_iw}|_v(s_iz)`."""
        z = self._numeric_point()
        col = self._numcols.get(v)
        if col is not None:
            return col
        W = self.W
        chain = []
        k = v
        while k:
            p, k2 = W.parent[k]
            chain.append(p)
            k = k2
        pts = [z]
        for p in chain:
            z = self._ST[p] * z
            pts.append(z)
        lengths = W.lengths
        left = W.left
        vec = {0: QQ(1)}
        for idx in range(len(chain) - 1, -1, -1):
            p = chain[idx]
            a = self._arows[p].dot_product(pts[idx])
            new = dict(vec)
            lp = left[p]
            for w2, val in vec.items():
                w = lp[w2]
                if w is not None and lengths[w] == lengths[w2] + 1:
                    new[w] = new.get(w, 0) - a * val
            vec = {k: x for k, x in new.items() if x}
        self._numcols[v] = vec
        return vec

    def _numeric_structure_constants(self, ku, kv):
        """Non-equivariant structure constants `c_{uv}^w` (`\\ell(w)=\\ell(u)+\\ell(v)`),
        computed exactly from localisations evaluated at a regular point."""
        W = self.W
        L = W.lengths[ku] + W.lengths[kv]
        if L > W.max_length:
            return {}
        up_v = set(W.bruhat_upper_set(kv, L))
        cand = [z for z in W.bruhat_upper_set(ku, L) if z in up_v]
        c = {}
        for z in cand:
            col = self._num_column(z)
            val = col.get(ku, 0) * col.get(kv, 0)
            for z2, cz in c.items():
                x = col.get(z2)
                if x:
                    val -= cz * x
            if val:
                c[z] = val / col[z]
        out = {z: x for z, x in c.items() if W.lengths[z] == L}
        assert all(x in ZZ for x in out.values())
        return out

    # ------------------------------------------------------------------
    #  operators
    # ------------------------------------------------------------------
    def right_divided_difference(self, i, x):
        r"""Right BGG operator `\partial_i` (only for `G/B`), in the presentation of ``x``:
        `\partial_iX_w=X_{ws_i}` if `ws_i<w`; on GKM functions
        `(\partial_if)(v)=(f(v)-f(vs_i))/v(\alpha_i)`; on polynomials it acts on ``x``."""
        if self.W.parabolic:
            raise ValueError("right operators are only defined on G/B")
        W = self.W
        p = self.root_data.position[int(i)]
        kind = self._kind(x)
        if kind == 'borel':
            return self.divided_difference(i, x)
        if kind == 'schubert':
            d = {}
            for k, a in self._schubert_to_dict(x).items():
                if p in self._right_descent_set(k):
                    u = W.right_multiply(k, p)
                    d[u] = d.get(u, 0) + a
            return self._schubert_from_dict(d)
        f = self._gkm_to_dict(x)
        out = {}
        for v in range(W.size):
            vs = W.right_multiply(v, p)
            num = f.get(v, 0) - f.get(vs, 0)
            if num:
                q, rem = self.base_ring(num).quo_rem(self.poly.lin_root(W.root_image(v, p)))
                if rem:
                    raise ValueError("not a GKM class")
                out[v] = q
        return self._gkm_from_dict(out)

    def left_divided_difference(self, i, x):
        r"""Left BGG operator `\delta_i` (acts on the equivariant parameters).

        On GKM functions `(\delta_if)(v)=(s_i(f(s_iv))-f(v))/\alpha_i`; on polynomials
        `(f(x,s_iy)-f)/\alpha_i(y)`; on Schubert classes
        `\delta_i(cX_w)=\delta_i(c)X_w+s_i(c)X_{s_iw}` (the last term if `s_iw<w`)."""
        W = self.W
        P = self.poly
        p = self.root_data.position[int(i)]
        a = P.lin_root(tuple(1 if q == p else 0 for q in range(self.root_data.rank)))
        kind = self._kind(x)
        if kind == 'borel':
            f = self.borel_ring(x)
            m = P.m
            imgs = list(P.x) + [self.borel_ring(t) for t in P._yrefl[p]]
            g = f(*imgs) - f
            return g // self.borel_ring(a)
        if kind == 'schubert':
            d = defaultdict(lambda: self._zero)
            for k, c in self._schubert_to_dict(x).items():
                sc = P.reflect_y(p, c)
                dc = (sc - c) // a
                if dc:
                    d[k] += dc
                if W.vectors[k][p] < 0:
                    d[W.left[p][k]] += sc
            return self._schubert_from_dict(d)
        f = self._gkm_to_dict(x)
        out = {}
        for v in range(W.size):
            sv = W.left[p][v]
            num = P.reflect_y(p, f.get(sv, self._zero)) - f.get(v, self._zero)
            if num:
                q, rem = num.quo_rem(a)
                if rem:
                    raise ValueError("not a GKM class")
                out[v] = q
        return self._gkm_from_dict(out)

    def left_action(self, i, x):
        r"""Left action of `s_i` (`T`-equivariant twisted action of `W` on `G/P`)."""
        W = self.W
        P = self.poly
        p = self.root_data.position[int(i)]
        kind = self._kind(x)
        if kind == 'borel':
            f = self.borel_ring(x)
            imgs = list(P.x) + [self.borel_ring(t) for t in P._yrefl[p]]
            return f(*imgs)
        if kind == 'gkm':
            f = self._gkm_to_dict(x)
            out = {}
            for v in range(W.size):
                val = P.reflect_y(p, f.get(W.left[p][v], self._zero))
                if val:
                    out[v] = val
            return self._gkm_from_dict(out)
        a = P.lin_root(tuple(1 if q == p else 0 for q in range(self.root_data.rank)))
        return x + a * self.left_divided_difference(i, x)

    def right_action(self, i, x):
        r"""Right action of `s_i` on `H_T^*(G/B)` (acts on ``x``), `s_i=1-c_1(L_{\alpha_i})\partial_i`."""
        if self.W.parabolic:
            raise ValueError("the right action is only defined on G/B")
        kind = self._kind(x)
        if kind == 'borel':
            return self.reflect_x(i, x)
        if kind == 'gkm':
            W = self.W
            p = self.root_data.position[int(i)]
            f = self._gkm_to_dict(x)
            return self._gkm_from_dict({v: f[W.right_multiply(v, p)] for v in range(W.size)
                                        if W.right_multiply(v, p) in f})
        p = self.root_data.position[int(i)]
        alpha = tuple(1 if q == p else 0 for q in range(self.root_data.rank))
        dx = self.right_divided_difference(i, x)
        res = x
        for w, a in dx.monomial_coefficients().items():
            res = res - a * self.multiply_by_root(alpha, w)
        return res

    # ------------------------------------------------------------------
    #  integration, checks, forgetful map
    # ------------------------------------------------------------------
    def integral(self, x):
        r"""Push-forward `H_T^*(G/P)\to H_T^*(pt)=S`."""
        kind = self._kind(x)
        top = self.W.longest
        if kind == 'schubert':
            return x.coefficient(self.W.words[top])
        if kind == 'borel':
            g = self.poly.to_internal(x)
            for i in reversed(self.W.words[top]):
                g = self.poly.ddx(self.root_data.position[i], g)
            return self.poly.at_identity(g)
        f = self._gkm_to_dict(x)
        F = self.base_ring.fraction_field()
        tot = F.zero()
        for v, a in f.items():
            tot += F(a) / F(self._euler_k(v))
        if tot.denominator() != 1:
            tot = tot.numerator() / tot.denominator()
            if tot not in self.base_ring:
                raise ValueError("not a GKM class (integral is not a polynomial)")
        return self.base_ring(tot)

    push_forward = integral

    def is_gkm(self, g):
        """Check the GKM condition along all `T`-curves."""
        W = self.W
        f = self._gkm_to_dict(self.to_gkm(g))
        for v in range(W.size):
            fv = f.get(v, self._zero)
            for u, b in W.gkm_neighbours(v):
                if u < v:
                    continue
                d = fv - f.get(u, self._zero)
                if d and d.quo_rem(self.poly.lin_root(b.root))[1]:
                    return False
        return True

    def forget(self, x):
        """Non-equivariant limit (``y = 0``) as an element of the ordinary cohomology."""
        H = self.flag.cohomology()
        c = self.to_schubert(x)
        d = {}
        for w, a in c.monomial_coefficients().items():
            a0 = a.constant_coefficient()
            if a0:
                d[w] = a0
        return H.schubert_basis._from_dict(d)

    def orbit_sum(self, f):
        r"""`\frac1{|W^P|}\sum_v f|_v` for a Borel polynomial (Maple ``orbit_sum``)."""
        g = self.borel_to_gkm(f)
        return sum(g.monomial_coefficients().values(), self._zero) / self.W.size

    def point_class(self, v):
        r"""Class of the `T`-fixed point `v` (GKM presentation)."""
        k = self._idx(v)
        return self._gkm_from_dict({k: self._euler_k(k)})

    def top_double_schubert_polynomial(self):
        return self.double_schubert_polynomial(self.W.words[self.W.longest])

    def clear_cache(self):
        self._xi.clear()
        self._prod_cache.clear()


# ======================================================================
#  Ordinary cohomology
# ======================================================================

class Cohomology(_CohomologyBase):
    r"""`H^*(G/P;\QQ)` with its Borel and Schubert presentations.

    EXAMPLES::

        sage: from bgg_sage import FlagManifold
        sage: H = FlagManifold('A2').cohomology()
        sage: x1, x2, x3 = H.gens()
        sage: H.to_schubert(x1*x2 + x1^2)
        X[1,2] + X[2,1]
        sage: H.schubert_polynomials()
        {(): 1, (1,): x1, (2,): x1 + x2, (2, 1): x1^2, (1, 2): x1*x2, (1, 2, 1): x1^2*x2}
        sage: H.X(1) * H.X(2)
        X[1,2] + X[2,1]
    """

    def __init__(self, flag):
        _CohomologyBase.__init__(self, flag, False)

    def _name(self):
        return "Cohomology"

    def _kind(self, x):
        if isinstance(x, _SageElement) and x.parent() is self.schubert_basis:
            return 'schubert'
        return 'borel'

    def to_schubert(self, x):
        if self._kind(x) == 'schubert':
            return x
        if isinstance(x, _SageElement):
            P = x.parent()
            HT = self.flag._cache.get('HT')
            if HT is not None and P is HT.schubert_basis:
                return HT.forget(x)
            if HT is not None and P is HT.gkm_space:
                return HT.forget(x)
        return self.borel_to_schubert(x)

    def to_borel(self, x):
        if self._kind(x) == 'borel':
            return self.borel_ring(x)
        return self.schubert_to_borel(x)

    def to_gkm(self, x):
        raise ValueError("the GKM presentation exists only for equivariant cohomology")

    def _coerce_borel(self, f):
        R = self.borel_ring
        try:
            return R(f)
        except (TypeError, ValueError):
            pass
        # an equivariant polynomial: set y = 0
        P = f.parent()
        names = P.variable_names()
        imgs = [R.gen(R.variable_names().index(n)) if n in R.variable_names() else 0 for n in names]
        return R(f(*imgs))

    def borel_to_schubert(self, f):
        r"""Characteristic map: `f\mapsto\sum_{w}\partial_w(f)|_{x=0}X_w` (Maple ``Char``)."""
        P = self.poly
        g = P.to_internal(self._coerce_borel(f))
        W = self.W
        res = {}
        c0 = g.constant_coefficient()
        if c0:
            res[0] = c0
        prev = {0: g}
        for l in range(1, W.max_length + 1):
            cur = {}
            for k in W.level(l):
                p, kp = W.parent[k]
                h = prev.get(kp)
                if h is None:
                    continue
                h = P.ddx(p, h)
                if h:
                    cur[k] = h
                    c = h.constant_coefficient()
                    if c:
                        res[k] = c
            if not cur:
                break
            prev = cur
        return self._schubert_from_dict(res)

    expand = borel_to_schubert

    def schubert_polynomial(self, w):
        """Schubert polynomial `S_w` (Borel representative of `X_w`)."""
        return self.poly.to_user(self._single_internal(self._idx(w)))

    def schubert_polynomials(self):
        """Dict ``word -> S_w`` for all `w\\in W^P`."""
        return {self.W.words[k]: self.poly.to_user(self._single_internal(k)) for k in range(self.W.size)}

    def _single_internal(self, k):
        D = self.flag._single_schubert_internal()
        W = self.W
        if not W.parabolic:
            return D[k]
        return D[self.flag.full_flag().weyl.index(W.words[k])]

    def top_class(self):
        """Borel representative of the point class (the top Schubert polynomial)."""
        return self.schubert_polynomial(self.W.words[self.W.longest])

    def relative_top_class(self):
        r"""`\prod_{\beta\in\Phi^+\setminus\Phi_P^+}\beta/|W^P|` -- a `W_P`-invariant
        representative of the point class of `G/P`."""
        rd = self.root_data
        J = set(self.W.parabolic)
        f = self.borel_ring.one()
        for b in rd.positive_roots:
            if all(c == 0 or rd.index_set[q] in J for q, c in enumerate(b.root)):
                continue
            f *= self.root(b.root)
        return f / self.W.size

    def schubert_to_borel(self, c):
        Ri = self.poly.Ri
        g = Ri.zero()
        for k, a in self._schubert_to_dict(c).items():
            g += a * self._single_internal(k)
        return self.poly.to_user(g)

    def _structure_constants(self, ku, kv, method=None):
        method = method or self.flag.product_method
        W = self.W
        L = W.lengths[ku] + W.lengths[kv]
        if method == 'borel':
            g = self._single_internal(ku) * self._single_internal(kv)
            out = {}
            c = self.borel_to_schubert(self.poly.to_user(g))
            for w, a in c.monomial_coefficients().items():
                out[W.index(w)] = a
            return out
        HT = self.flag.equivariant_cohomology()
        if method == 'gkm':
            return HT._numeric_structure_constants(ku, kv)
        res = HT._structure_constants(ku, kv)
        out = {}
        for k, a in res.items():
            if W.lengths[k] == L:
                a0 = a.constant_coefficient()
                if a0:
                    out[k] = a0
        return out

    def integral(self, x):
        """Degree of the top-dimensional part."""
        c = self.to_schubert(x)
        return c.coefficient(self.W.words[self.W.longest])

    def poincare_pairing(self, u, v):
        r"""`\int_{G/P} X_uX_v`."""
        return self.integral(self.schubert_class(u) * self.schubert_class(v))

    def right_action(self, i, x):
        r"""Right action of `s_i` on `H^*(G/B)`: `s_i = 1 - c_1(L_{\alpha_i})\partial_i`."""
        if self.W.parabolic:
            raise ValueError("the right action is only defined on G/B")
        if self._kind(x) == 'borel':
            return self.reflect_x(i, x)
        W = self.W
        p = self.root_data.position[int(i)]
        alpha = tuple(1 if q == p else 0 for q in range(self.root_data.rank))
        res = x
        for w, a in x.monomial_coefficients().items():
            k = W.index(w)
            if p in W.right_descents(k):
                res = res - a * self.multiply_by_root(alpha, W.words[W.right_multiply(k, p)])
        return res

    def right_divided_difference(self, i, x):
        if self.W.parabolic:
            raise ValueError("right operators are only defined on G/B")
        if self._kind(x) == 'borel':
            return self.divided_difference(i, x)
        W = self.W
        p = self.root_data.position[int(i)]
        d = {}
        for w, a in x.monomial_coefficients().items():
            k = W.index(w)
            if p in W.right_descents(k):
                u = W.right_multiply(k, p)
                d[u] = d.get(u, 0) + a
        return self._schubert_from_dict(d)

    def integral_representatives(self, generators, degree, names=None):
        r"""Integral relations between Schubert classes and monomials in ``generators``
        in a given degree (Maple ``Schubert_Polynomials``).

        INPUT:

        - ``generators`` -- list of homogeneous Borel polynomials, or a dict
          ``name -> polynomial``
        - ``degree`` -- the cohomological degree (= length)

        OUTPUT: list of pairs ``(schubert_element, polynomial_in_generators)`` obtained from
        the Hermite normal form of the matrix ``[ Char(m) | Id ]`` over the monomials ``m``.
        Rows with a nonzero Schubert part express (integral combinations of) Schubert classes
        by polynomials in the generators; rows with zero Schubert part are relations.
        """
        from sage.all import PolynomialRing, WeightedIntegerVectors
        if isinstance(generators, dict):
            names = list(generators)
            gens = [generators[n] for n in names]
        else:
            gens = list(generators)
            if names is None:
                names = ['g%d' % (i + 1) for i in range(len(gens))]
        gens = [self._coerce_borel(g) for g in gens]
        degs = [g.degree() for g in gens]
        G = PolynomialRing(QQ, len(names), names)
        W = self.W
        cols = W.level(degree)
        monos = []
        for e in WeightedIntegerVectors(degree, degs):
            monos.append(tuple(e))
        monos.sort(reverse=True)
        rows = []
        for e in monos:
            f = prod((g ** a for g, a in zip(gens, e)), self.borel_ring.one())
            ch = self.borel_to_schubert(f)
            row = [ch.coefficient(W.words[k]) for k in cols] + [1 if e2 == e else 0 for e2 in monos]
            rows.append(row)
        A = matrix(QQ, rows)
        den = A.denominator()
        if den == 1:
            H = matrix(ZZ, A).hermite_form(include_zero_rows=False)
        else:
            H = A.echelon_form()
        out = []
        for row in H.rows():
            lhs = self._schubert_from_dict({k: row[j] for j, k in enumerate(cols) if row[j]})
            rhs = sum((row[len(cols) + t] * G.monomial(*e) for t, e in enumerate(monos)), G.zero())
            if lhs or rhs:
                out.append((lhs, rhs))
        return out
