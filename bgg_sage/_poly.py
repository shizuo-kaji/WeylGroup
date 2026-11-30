r"""
Polynomial rings for the Borel presentation, and fast Weyl group actions on them.

User-visible rings use the chosen coordinate system (``x_k`` = Borel / `G/B` side,
``y_k`` = equivariant parameters).  Divided differences on the ``x`` side are
computed in an *internal* basis (fundamental weights, completed by a basis of the
`W`-fixed subspace), in which a simple reflection changes a single variable,
``u_p -> u_p - alpha_p(u)``; this is one call of Singular's ``subst``.
"""

from weakref import WeakKeyDictionary

from sage.all import QQ, PolynomialRing, matrix, vector, identity_matrix
from sage.libs.singular.function import singular_function

_subst_raw = singular_function('subst')


def _integral(f):
    """True if all coefficients of ``f`` are integers."""
    return f.denominator() == 1


def _subst(f, var, img):
    r"""Singular's ``subst`` (one variable -> polynomial), made safe.

    Passing polynomials with non-integral rational coefficients through
    ``singular_function`` corrupts memory (SIGABRT later on); we therefore clear the
    denominator of ``f``.  ``img`` must have integral coefficients (checked by callers).
    """
    d = f.denominator()
    if d == 1:
        return _subst_raw(f, var, img)
    return _subst_raw(f * d, var, img) / d


def _linear(coeffs, gens):
    s = 0
    for c, g in zip(coeffs, gens):
        if c:
            s += c * g
    return s


def _unit(r, p):
    v = [0] * r
    v[p] = 1
    return v


class PolynomialFramework:
    r"""Rings and maps for a root datum in a given coordinate system.

    Attributes
    ----------
    R : user Borel ring ``QQ[x_1..x_m]`` (or ``QQ[x, y]`` if equivariant)
    S : coefficient ring ``QQ[y_1..y_m]`` (``QQ`` if not equivariant)
    Ri : internal ring ``QQ[u_1..u_m]`` (or ``QQ[u, y]``)
    """

    def __init__(self, root_data, coordinates, equivariant=False):
        rd = root_data
        user = rd.coordinates(coordinates)
        self.root_data = rd
        self.user = user
        self.equivariant = equivariant
        m = user.dimension
        r = rd.rank
        self.m = m
        xn = ['x%d' % (k + 1) for k in range(m)]
        yn = ['y%d' % (k + 1) for k in range(m)]
        un = ['u%d' % (k + 1) for k in range(m)]
        if equivariant:
            self.S = PolynomialRing(QQ, m, yn, order='degrevlex')
            self.R = PolynomialRing(QQ, 2 * m, xn + yn, order='degrevlex')
            self.Ri = PolynomialRing(QQ, 2 * m, un + yn, order='degrevlex')
        else:
            self.S = QQ
            self.R = PolynomialRing(QQ, m, xn, order='degrevlex')
            self.Ri = PolynomialRing(QQ, m, un, order='degrevlex')
        self.x = self.R.gens()[:m]
        self.y = self.S.gens() if equivariant else ()
        self.u = self.Ri.gens()[:m]
        self.yi = self.Ri.gens()[m:]

        # internal basis: columns of B are internal basis vectors in user coordinates
        if user.name == 'e':
            cols = [vector(QQ, v) for v in rd.fundamental_weights_ambient]
            if m > r:
                cols += list(user.pairing.right_kernel_matrix().rows())
            B = matrix(QQ, [list(c) for c in cols]).transpose()
        else:
            B = matrix(QQ, [list(user.from_weight(_unit(r, p))) for p in range(r)]).transpose()
        self.B = B
        self.Binv = B.inverse()
        self.trivial_basis = (B == identity_matrix(QQ, m))
        self.alpha_int = [self.Binv * user.from_root(_unit(r, p)) for p in range(r)]
        u = self.u
        self.alpha_u = [_linear(a, u) for a in self.alpha_int]
        self.refl_image = [u[p] - self.alpha_u[p] for p in range(r)]
        self._refl_full = []
        for p in range(r):
            imgs = list(self.Ri.gens())
            imgs[p] = self.refl_image[p]
            self._refl_full.append(imgs)
        # fast path (Singular subst) only for non-monomial integral images
        self._monomial_image = [len(img.monomials()) <= 1 or not _integral(img) for img in self.refl_image]

        # conversions user <-> internal (x side)
        g = self.Ri.gens()
        self._to_int = [_linear(self.Binv.column(k), u) for k in range(m)] + list(self.yi)
        X = self.R.gens()
        self._to_user = [_linear(B.column(k), X[:m]) for k in range(m)] + list(X[m:])
        if equivariant:
            # u_k -> b^int_k as a y-linear form (localisation at the identity)
            self._at_identity = [_linear(B.column(k), self.yi) for k in range(m)] + list(self.yi)
        # user reflections on the y side, with a fast strategy for each
        self._yrefl = []
        self._ymode = []
        if equivariant:
            for p in range(r):
                S_p = user.reflection[p]
                imgs = [_linear(S_p.column(k), self.y) for k in range(m)]
                self._yrefl.append(imgs)
                changed = [k for k in range(m) if imgs[k] != self.y[k]]
                sp = user.signed_reflections[p]
                if (len(changed) == 1 and len(imgs[changed[0]].monomials()) > 1
                        and _integral(imgs[changed[0]])):
                    self._ymode.append(('subst', self.y[changed[0]], imgs[changed[0]]))
                elif sp is not None:
                    self._ymode.append(('perm', sp))
                else:
                    self._ymode.append(('call',))
        self._lin_cache = {}
        self._elt_matrix = WeakKeyDictionary()
        self._signed_actions = WeakKeyDictionary()

    def __reduce__(self):
        return (PolynomialFramework, (self.root_data, self.user.name, self.equivariant))

    # ------------------------------------------------------------------
    #  ambient vectors as linear forms
    # ------------------------------------------------------------------
    def ambient_user_vector(self, v):
        """User coordinates of an ambient vector (projected to the root span for 'w', 'a')."""
        v = vector(QQ, v)
        if self.user.name == 'e':
            return v
        lam = [v.dot_product(c) for c in self.root_data.simple_coroots_ambient]
        return self.user.from_weight(lam)

    def ambient_internal_vector(self, v):
        return self.Binv * self.ambient_user_vector(v)

    def ambient_x(self, v):
        """Ambient vector as an internal ``x`` (``u``) linear form."""
        return _linear(self.ambient_internal_vector(v), self.u)

    def ambient_y_internal(self, v):
        """Ambient vector as a ``y`` linear form inside the internal ring."""
        return _linear(self.ambient_user_vector(v), self.yi)

    def weight_x(self, lam):
        """Weight (weight coordinates) as an internal ``x`` linear form."""
        return _linear(self.Binv * self.user.from_weight(lam), self.u)

    def root_x(self, c):
        return _linear(self.Binv * self.user.from_root(c), self.u)

    # ------------------------------------------------------------------
    #  conversions
    # ------------------------------------------------------------------
    def to_internal(self, f):
        """User Borel polynomial -> internal polynomial."""
        f = self.R(f)
        g = self.Ri(f.dict()) if f else self.Ri.zero()
        if self.trivial_basis or not g:
            return g
        return g(*self._to_int)

    def to_user(self, g):
        """Internal polynomial -> user Borel polynomial."""
        g = self.Ri(g)
        if not g:
            return self.R.zero()
        if not self.trivial_basis:
            g = g(*self._to_int_inverse())
        return self.R(g.dict())

    def _to_int_inverse(self):
        try:
            return self._inv_imgs
        except AttributeError:
            self._inv_imgs = [_linear(self.B.column(k), self.u) for k in range(self.m)] + list(self.yi)
            return self._inv_imgs

    def y_only(self, g):
        """An element of ``Ri`` (or ``R``) not involving ``x``/``u`` -> element of ``S``."""
        if not self.equivariant:
            return QQ(g.constant_coefficient()) if g else QQ(0)
        m = self.m
        d = {}
        for e, c in g.dict().items():
            d[e[m:]] = c
        return self.S(d)

    def embed_y(self, h):
        """Element of ``S`` -> element of ``Ri`` (internal ring)."""
        m = self.m
        z = (0,) * m
        return self.Ri({z + tuple(e): c for e, c in self.S(h).dict().items()})

    def embed_y_user(self, h):
        """Element of ``S`` -> element of the user ring ``R``."""
        m = self.m
        z = (0,) * m
        return self.R({z + tuple(e): c for e, c in self.S(h).dict().items()})

    def embed_x(self, g, ring):
        """Element of an ``x``-only ring with ``m`` variables -> ``ring`` (positionally)."""
        m = self.m
        n = ring.ngens() - m
        z = (0,) * n
        return ring({tuple(e) + z: c for e, c in g.dict().items()})

    # ------------------------------------------------------------------
    #  Weyl group action on the x side (internal) and divided differences
    # ------------------------------------------------------------------
    def reflect_x(self, p, g):
        """`s_p` acting on the ``x`` (= ``u``) variables of an internal polynomial."""
        if self._monomial_image[p]:
            return g(*self._refl_full[p])
        return _subst(g, self.u[p], self.refl_image[p])

    def ddx(self, p, g):
        r"""Right divided difference `\partial_p g = (g - s_p g)/\alpha_p` (internal)."""
        if not g:
            return g
        h = g - self.reflect_x(p, g)
        if not h:
            return h
        return h // self.alpha_u[p]

    def demazure_x(self, p, g):
        r"""Isobaric divided difference (used by K-theory; Laurent rings handled there)."""
        raise NotImplementedError

    def x_degree(self, g):
        m = self.m
        if not g:
            return -1
        return max(sum(e[:m]) for e in g.exponents())

    # ------------------------------------------------------------------
    #  y side
    # ------------------------------------------------------------------
    def lin_user(self, vec):
        """``sum vec_k y_k`` in ``S`` for a user coordinate vector."""
        return _linear(vec, self.y)

    def lin_root(self, c):
        """The positive/negative root with root coordinates ``c`` as an element of ``S``."""
        c = tuple(c)
        try:
            return self._lin_cache[c]
        except KeyError:
            v = _linear(self.user.from_root(c), self.y)
            self._lin_cache[c] = v
            return v

    def lin_weight(self, lam):
        """A weight given in weight coordinates as an element of ``S`` (user coords)."""
        return _linear(self.user.from_weight(lam), self.y)

    def reflect_y(self, p, h):
        """`s_p` acting on an element of ``S``."""
        if not h or h.is_constant():
            return h
        mode = self._ymode[p]
        if mode[0] == 'subst':
            return _subst(h, mode[1], mode[2])
        if mode[0] == 'perm':
            sp = mode[1]
            m = self.m
            out = {}
            for e, c in h.dict().items():
                nu = [0] * m
                s = 1
                for j in range(m):
                    a = e[j]
                    if a:
                        t, sg = sp[j]
                        nu[t] = a
                        if sg < 0 and a & 1:
                            s = -s
                out[tuple(nu)] = c if s > 0 else -c
            return self.S(out)
        return h(*self._yrefl[p])

    def act_y(self, word_positions, h):
        r"""`\sigma_w` on ``S`` for `w = s_{p_1}\cdots s_{p_k}` given by 0-based positions."""
        for p in reversed(word_positions):
            h = self.reflect_y(p, h)
        return h

    # ------------------------------------------------------------------
    #  localisation
    # ------------------------------------------------------------------
    def element_matrix(self, W, k):
        """Matrix of `w_k` on user coordinate vectors (cached by index)."""
        cache = self._elt_matrix.setdefault(W, {})
        M = cache.get(k)
        if M is not None:
            return M
        if k == 0:
            M = identity_matrix(QQ, self.m)
        else:
            p, kp = W.parent[k]
            M = self.user.reflection[p] * self.element_matrix(W, kp)
        M.set_immutable()
        cache[k] = M
        return M

    def localize_internal(self, g, W, k):
        """Localisation of an internal (equivariant) polynomial at the fixed point ``w_k``:
        substitute `x \\mapsto w_k(y)`.  Returns an element of ``S``."""
        if not g:
            return self.S.zero()
        if k == 0:
            return self.y_only(g(*self._at_identity))
        V = self.element_matrix(W, k) * self.B
        imgs = [_linear(V.column(j), self.yi) for j in range(self.m)] + list(self.yi)
        return self.y_only(g(*imgs))

    def signed_permutation(self, W, k):
        """If `w_k` acts on user coordinates by a signed permutation, return
        ``[(target, sign)]`` (``x_j -> sign*y_target``), else ``None`` (cached)."""
        cache = self._signed_actions.setdefault(W, {})
        if k in cache:
            return cache[k]
        if k == 0:
            out = tuple((j, 1) for j in range(self.m))
        else:
            p, parent = W.parent[k]
            simple = self.user.signed_reflections[p]
            previous = self.signed_permutation(W, parent)
            if simple is not None and previous is not None:
                out = tuple((simple[i][0], s * simple[i][1]) for i, s in previous)
            else:
                out = self.user.signed_permutation(self.element_matrix(W, k))
        cache[k] = out
        return out

    def localize_user(self, f, W, k):
        """Localisation at ``w_k`` of a *user* Borel polynomial (fast path for signed
        permutations; otherwise via the internal ring)."""
        sp = self.signed_permutation(W, k)
        if sp is None:
            return self.localize_internal(self.to_internal(f), W, k)
        m = self.m
        out = {}
        for e, c in self.R(f).dict().items():
            nu = list(e[m:])
            s = 1
            for j in range(m):
                a = e[j]
                if a:
                    t, sg = sp[j]
                    nu[t] += a
                    if sg < 0 and a & 1:
                        s = -s
            nu = tuple(nu)
            out[nu] = out.get(nu, 0) + (c if s > 0 else -c)
        return self.S({e: c for e, c in out.items() if c})

    def at_identity(self, g):
        """Localisation at the identity: ``x = y`` (internal polynomial -> ``S``)."""
        if not g:
            return self.S.zero()
        return self.y_only(g(*self._at_identity))

    def x_to_y(self, g):
        """An internal ``x``-only polynomial regarded as a polynomial in ``y`` (element of ``S``)."""
        if not self.equivariant:
            raise ValueError("not equivariant")
        return self.at_identity(self.Ri(g) if g.parent() is self.Ri else self.embed_x(g, self.Ri))
