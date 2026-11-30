r"""
The front-end class :class:`FlagManifold`.
"""

from sage.all import QQ, ZZ, SageObject, prod

from .roots import RootData
from .weyl import WeylQuotient
from ._poly import PolynomialFramework


class FlagManifold(SageObject):
    r"""The (generalised) flag manifold `G/P`.

    INPUT:

    - ``cartan_type`` -- e.g. ``'A3'``, ``['B', 3]``, ``'E8'`` (Bourbaki labelling)
    - ``parabolic`` -- node labels of the Levi of `P` (``()`` for `G/B`);
      e.g. ``FlagManifold('E8', parabolic=[1,3,4,5,6,7,8])`` is `E_8/P_2`
    - ``coordinates`` -- ``'e'`` (ambient `\varepsilon_k`), ``'w'`` (fundamental
      weights) or ``'a'`` (simple roots).  Default: ``'e'`` for types A--D, ``'w'`` otherwise.
    - ``product_method`` -- how ordinary cohomology multiplies Schubert classes:
      ``'gkm'`` (default; exact localisation at a regular point, works for every `G/P`),
      ``'equivariant'`` (symbolic equivariant structure constants, then ``y = 0``) or
      ``'borel'`` (multiply Schubert polynomials and expand; needs `G/B` polynomials).

    EXAMPLES::

        sage: from bgg_sage import FlagManifold
        sage: X = FlagManifold('A3')
        sage: X
        Flag manifold A3/B
        sage: X.dimension(), len(X.weyl)
        (6, 24)
        sage: FlagManifold('A3', parabolic=[1, 3])      # the Grassmannian Gr(2,4)
        Flag manifold A3/P{1,3}
    """

    def __init__(self, cartan_type, parabolic=(), coordinates=None, product_method='gkm', max_length=None):
        self.root_data = RootData(cartan_type)
        self.cartan_type = self.root_data.cartan_type
        self.parabolic = tuple(sorted(int(j) for j in parabolic))
        self.coordinates = coordinates or self.root_data.default_coordinates()
        self.weyl = WeylQuotient(self.root_data, self.parabolic, max_length=max_length)
        self.product_method = product_method
        self._cache = {}
        self._frameworks = {}

    def _repr_(self):
        t = self.cartan_type
        name = '%s%s' % (t.type(), t.rank()) if t.is_irreducible() else str(t)
        if self.parabolic:
            return "Flag manifold %s/P{%s}" % (name, ','.join(map(str, self.parabolic)))
        return "Flag manifold %s/B" % name

    def dimension(self):
        """Complex dimension (= length of the longest element of `W^P`)."""
        return self.weyl.max_length

    def euler_characteristic(self):
        return self.weyl.size

    def elements(self):
        """Canonical (lexicographically minimal) reduced words of `W^P`, by length."""
        return list(self.weyl.words)

    def _framework(self, equivariant):
        F = self._frameworks.get(equivariant)
        if F is None:
            F = PolynomialFramework(self.root_data, self.coordinates, equivariant)
            self._frameworks[equivariant] = F
        return F

    def full_flag(self):
        """The full flag manifold `G/B` with the same coordinates."""
        if not self.parabolic:
            return self
        F = self._cache.get('full')
        if F is None:
            F = FlagManifold(self.cartan_type, (), self.coordinates, self.product_method)
            self._cache['full'] = F
        return F

    # ------------------------------------------------------------------
    #  cohomology theories
    # ------------------------------------------------------------------
    def cohomology(self):
        """Ordinary rational cohomology `H^*(G/P)`."""
        H = self._cache.get('H')
        if H is None:
            from .cohomology import Cohomology
            H = Cohomology(self)
            self._cache['H'] = H
        return H

    def equivariant_cohomology(self):
        """`T`-equivariant rational cohomology `H_T^*(G/P)`."""
        H = self._cache.get('HT')
        if H is None:
            from .cohomology import EquivariantCohomology
            H = EquivariantCohomology(self)
            self._cache['HT'] = H
        return H

    def k_theory(self):
        """`T`-equivariant `K`-theory `K_T(G/P)\\otimes\\QQ`."""
        K = self._cache.get('KT')
        if K is None:
            from .ktheory import EquivariantKTheory
            K = EquivariantKTheory(self)
            self._cache['KT'] = K
        return K

    # ------------------------------------------------------------------
    #  top classes and Schubert polynomials on G/B (internal coordinates)
    # ------------------------------------------------------------------
    def _type(self):
        t = self.cartan_type
        if not t.is_irreducible():
            return None, t.rank()
        return t.type(), t.rank()

    def _single_top_internal(self):
        r"""A Borel representative `T` of the point class of `G/B` with `\partial_{w_0}T=1`."""
        F = self.full_flag()
        T = F._cache.get('single_top')
        if T is not None:
            return T
        P = F._framework(False)
        rd = F.root_data
        typ, n = F._type()
        d = rd.ambient_dimension
        eps = [P.ambient_x([1 if j == k else 0 for j in range(d)]) for k in range(d)]
        T = None
        if typ == 'A':
            T = prod((eps[i] ** (n - i) for i in range(n)), P.Ri.one())
        elif typ in ('B', 'C'):
            T = prod((eps[i] ** (2 * (n - i) - 1) for i in range(n)), P.Ri.one())
            if typ == 'B':
                T = T / 2 ** n
        elif typ == 'D':
            T = prod((eps[i] ** (2 * (n - i - 1)) for i in range(n - 1)), P.Ri.one()) / 2 ** (n - 1)
        elif typ == 'G':
            w1 = P.weight_x((1, 0))
            w2 = P.weight_x((0, 1))
            T = (-3 * w1 ** 6 + 2 * w1 ** 5 * w2) / 4
        if T is not None and typ in ('D', 'G') and not F._check_top(T, P):
            T = None
        if T is None:
            T = prod((P.root_x(b.root) for b in rd.positive_roots), P.Ri.one())
            T = T / rd.weyl_group_order()
        F._cache['single_top'] = T
        return T

    def _check_top(self, T, P):
        W = self.full_flag().weyl
        g = T
        for i in reversed(W.words[W.longest]):
            g = P.ddx(self.root_data.position[i], g)
        return g == 1

    def set_top_class(self, f):
        r"""Use the Borel polynomial ``f`` (ordinary ring, `\partial_{w_0}f=1`) as the top
        class for single Schubert polynomials (Maple ``schubertpolys(f)``)."""
        F = self.full_flag()
        P = F._framework(False)
        T = P.to_internal(f)
        if not F._check_top(T, P):
            raise ValueError("the polynomial does not satisfy d_{w0} f = 1")
        F._cache['single_top'] = T
        F._cache.pop('single', None)
        F._cache.pop('double', None)
        F._cache.pop('double_top', None)

    def _single_schubert_internal(self):
        """dict ``full index -> S_w`` (internal coordinates), computed top-down on G/B."""
        F = self.full_flag()
        D = F._cache.get('single')
        if D is not None:
            return D
        D = F._top_down(F._single_top_internal(), F._framework(False))
        F._cache['single'] = D
        return D

    def _top_down(self, top, P):
        W = self.weyl
        w0 = W.longest
        D = {w0: top}
        for l in range(W.max_length, 0, -1):
            for k in W.level(l):
                g = D.get(k)
                if g is None:
                    continue
                for j in W.right_descents(k):
                    u = W.right_multiply(k, j)
                    if u not in D:
                        D[u] = P.ddx(j, g)
        return D

    def _double_top_internal(self):
        r"""Borel representative `\mathfrak S_{w_0}(x,y)` of the point class at `w_0`."""
        F = self.full_flag()
        T = F._cache.get('double_top')
        if T is not None:
            return T
        P = F._framework(True)
        rd = F.root_data
        typ, n = F._type()
        d = rd.ambient_dimension
        unit = lambda k: [1 if j == k else 0 for j in range(d)]
        xs = [P.ambient_x(unit(k)) for k in range(d)]
        ys = [P.ambient_y_internal(unit(k)) for k in range(d)]
        one = P.Ri.one()
        T = None
        if typ == 'A':
            T = prod((xs[i] - ys[j] for i in range(n) for j in range(n - i)), one)
        elif typ in ('B', 'C'):
            T = prod((xs[i] - ys[j] for i in range(n) for j in range(i, n)), one)
            T *= prod((xs[i] + ys[j] for i in range(n) for j in range(i + 1, n)), one)
            if typ == 'B':
                T = T / 2 ** n
        if T is None:
            T = F._double_top_general()
        F._cache['double_top'] = T
        return T

    def _double_top_general(self):
        r"""Solve `\sum_u c_u(y)S_u(x)` = point class at `w_0`, using
        `S_u(x)=\sum_{u=v\cdot w}S_v(y)X_w` (unitriangular in the left weak order)."""
        W = self.weyl
        P1 = self._framework(True)
        single = self._single_schubert_internal()
        Ri = P1.Ri
        Sx = {k: P1.embed_x(g, Ri) for k, g in single.items()}
        Sy = {k: P1.at_identity(g) for k, g in Sx.items()}
        acc = {}
        coeff = {}
        zero = P1.S.zero()
        for l in range(W.max_length, -1, -1):
            for u in W.level(l):
                c = P1.S.one() if l == W.max_length else -acc.pop(u, zero)
                if not c:
                    continue
                coeff[u] = c
                # all proper suffixes w of u, with u = v . w
                seen = {u: 0}
                frontier = [u]
                while frontier:
                    new = []
                    for z in frontier:
                        v = seen[z]
                        for p in W.left_descents(z):
                            z2 = W.left[p][z]
                            if z2 in seen:
                                continue
                            v2 = W.right_multiply(v, p)
                            seen[z2] = v2
                            new.append(z2)
                            acc[z2] = acc.get(z2, zero) + c * Sy[v2]
                    frontier = new
        T = Ri.zero()
        for u, c in coeff.items():
            T += P1.embed_y(c) * Sx[u]
        return T

    def _double_schubert_internal(self):
        F = self.full_flag()
        D = F._cache.get('double')
        if D is not None:
            return D
        D = F._top_down(F._double_top_internal(), F._framework(True))
        F._cache['double'] = D
        return D

    # ------------------------------------------------------------------
    #  Weyl group utilities (Maple WeylOps)
    # ------------------------------------------------------------------
    def minimal_representative(self, w):
        """Canonical reduced word of the minimal representative of the coset `wW_P`
        (Maple ``minrep`` / ``reduce``)."""
        return self.weyl.words[self.weyl.element(w)]

    reduce = minimal_representative

    def length(self, w):
        return self.weyl.lengths[self.weyl.element(w)]

    def multiply(self, u, v):
        """Canonical word of `u\\cdot v` (cosets for `G/P`)."""
        W = self.weyl
        return W.words[W.left_word_multiply(W.words[W.element(u)], W.element(v))]

    def inverse(self, w):
        return self.weyl.words[self.weyl.inverse(self.weyl.element(w))]

    def left_descents(self, w):
        rd = self.root_data
        return [rd.index_set[p] for p in self.weyl.left_descents(self.weyl.element(w))]

    def right_descents(self, w):
        """Right descent set (Maple ``descent``)."""
        rd = self.root_data
        return [rd.index_set[p] for p in self.weyl.right_descents(self.weyl.element(w))]

    def bruhat_le(self, u, v):
        return self.weyl.bruhat_le(self.weyl.element(u), self.weyl.element(v))

    def positive_roots(self):
        """Positive roots in root coordinates."""
        return [b.root for b in self.root_data.positive_roots]

    def relative_positive_roots(self):
        r"""`\Phi^+\setminus\Phi_P^+` (Maple ``relative_roots``): the weights of
        `T_{eP}(G/P)`."""
        rd = self.root_data
        J = set(self.parabolic)
        return [b.root for b in rd.positive_roots
                if not all(c == 0 or rd.index_set[q] in J for q, c in enumerate(b.root))]

    def reflection_word(self, root):
        """Canonical word of the reflection `s_\\beta` (Maple ``e2ref``); for `G/P` the
        minimal representative of `s_\\beta W_P`."""
        rd = self.root_data
        c = tuple(int(x) for x in root)
        if rd.is_negative(c):
            c = tuple(-x for x in c)
        b = rd.positive_roots[rd.root_index(c)]
        return self.weyl.words[self.weyl.reflect(b, 0)]

    def one_line(self, w):
        r"""One-line notation for classical types (``'e'`` coordinates):
        the list `[\pm\pi(1),\dots]` with `w(\varepsilon_i)=\pm\varepsilon_{\pi(i)}` (Maple ``oneline``)."""
        if self.coordinates != 'e':
            raise ValueError("one-line notation needs 'e' coordinates")
        P = self._framework(False)
        F = self.full_flag()
        M = P.element_matrix(F.weyl, F.weyl.element(w))
        out = []
        for j in range(M.ncols()):
            nz = [(i, c) for i, c in enumerate(M.column(j)) if c]
            if len(nz) != 1 or nz[0][1] not in (1, -1):
                raise ValueError("not a signed permutation")
            out.append(int(nz[0][1]) * (nz[0][0] + 1))
        return out

    def weyl_action_on_weight(self, w, lam):
        """`w(\\lambda)` for a weight in weight coordinates."""
        F = self.full_flag()
        return F.weyl.weight_action(F.weyl.element(w), tuple(lam))

    # ------------------------------------------------------------------
    #  graphs and generators
    # ------------------------------------------------------------------
    def bruhat_graph(self, labels='word'):
        """Hasse diagram of the Bruhat order on `W^P` (see :mod:`bgg_sage.graphs`)."""
        from .graphs import bruhat_graph
        return bruhat_graph(self, labels=labels)

    def gkm_graph(self, labels='word'):
        """The GKM graph (all `T`-curves, edge labels = roots)."""
        from .graphs import gkm_graph
        return gkm_graph(self, labels=labels)

    def weak_order_graph(self, side='left', labels='word'):
        from .graphs import weak_order_graph
        return weak_order_graph(self, side=side, labels=labels)

    def reflection_bruhat_graph(self, roots, labels='word'):
        """Bruhat graph modulo the reflection subgroup generated by ``roots``."""
        from .graphs import reflection_bruhat_graph
        return reflection_bruhat_graph(self, roots, labels=labels)

    def toda_watanabe_generators(self):
        """Special generators for exceptional types (see :mod:`bgg_sage.exceptional`)."""
        from .exceptional import toda_watanabe
        return toda_watanabe(self)
